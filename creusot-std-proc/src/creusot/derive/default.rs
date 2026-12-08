use super::visibility::{self, VisibilityExt};
use proc_macro2::{Span, TokenStream};
use quote::{quote, quote_spanned};
use std::mem;
use syn::{
    Data, DeriveInput, Fields, GenericParam, Generics, Ident, Visibility, parse_macro_input,
    parse_quote, spanned::Spanned,
};

/// Derive `Default` and `creusot_std::Default` on the given type.
pub fn derive_default(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    let name = input.ident;

    let generics = add_trait_bounds(input.generics);
    let (impl_generics, ty_generics, where_clause) = generics.split_for_impl();

    let internal_span = proc_macro::Span::def_site().into();
    let internal = Ident::new("internal_default_postcondition", internal_span);

    let body_code = default_body(&input.data);
    let (body_spec, internal_exprs, vis) = default_spec(&input.data, &input.vis);

    if internal_exprs.is_empty() {
        quote! {
            impl #impl_generics ::core::default::Default for #name #ty_generics #where_clause {
                #[::creusot_std::macros::ensures(#body_spec)]
                fn default() -> Self {
                    #body_code
                }
            }
        }
    } else {
        let transparency = vis.format_transparency();

        quote! {
            impl #impl_generics ::core::default::Default for #name #ty_generics #where_clause {
                #[::creusot_std::macros::ensures(#body_spec)]
                #[::creusot_std::macros::ensures(Self::#internal(result))]
                fn default() -> Self {
                    #body_code
                }
            }

            impl #impl_generics #name #ty_generics #where_clause {
                #[::creusot_std::macros::logic(#transparency, inline, prophetic)]
                fn #internal(result: Self) -> bool {
                    #(#internal_exprs) && *
                }
            }
        }
    }
    .into()
}

/// Add `::std::defaut::Default` to these bounds.
fn add_trait_bounds(mut generics: Generics) -> Generics {
    for param in &mut generics.params {
        if let GenericParam::Type(ref mut type_param) = *param {
            type_param.bounds.push(parse_quote!(::core::default::Default));
        }
    }
    generics
}

/// The body of `default`.
fn default_body(data: &Data) -> TokenStream {
    match data {
        Data::Struct(data_struct) => {
            let fs = fields_set_to_default(&data_struct.fields);
            quote!( Self #fs )
        }
        Data::Enum(data_enum) => {
            let Some(default_variant) = data_enum
                .variants
                .iter()
                .find(|v| v.attrs.iter().any(|a| a.path().is_ident("default")))
            else {
                return syn::Error::new(Span::call_site(), "no default declared")
                    .into_compile_error();
            };

            let var_name = &default_variant.ident;
            let fs = fields_set_to_default(&default_variant.fields);

            quote!( Self :: #var_name #fs )
        }
        Data::Union(_) => {
            syn::Error::new(Span::call_site(), "this trait cannot be derived for unions")
                .into_compile_error()
        }
    }
}

/// Outputs `{ (f: FType::default(),)* }`, `((Type::default(),)*)` or an empty stream.
fn fields_set_to_default(fields: &Fields) -> TokenStream {
    match fields {
        Fields::Named(fields) => {
            let fs = fields.named.iter().map(|f| {
                let name = &f.ident;
                quote_spanned! { f.span() => #name: ::core::default::Default::default() }
            });
            quote! { { #(#fs),* } }
        }
        Fields::Unnamed(fields) => {
            let fs = fields.unnamed.iter().map(|f| {
                quote_spanned! { f.span() => ::core::default::Default::default() }
            });
            quote! { ( #(#fs),* ) }
        }
        Fields::Unit => quote!({}),
    }
}

/// The body of the ensures clause.
fn default_spec(data: &Data, vis: &Visibility) -> (TokenStream, Vec<TokenStream>, Visibility) {
    match data {
        Data::Struct(data_struct) => fields_are_default(&data_struct.fields, true, vis),
        Data::Enum(data_enum) => {
            let Some(default_variant) = data_enum
                .variants
                .iter()
                .find(|v| v.attrs.iter().any(|a| a.path().is_ident("default")))
            else {
                return (
                    syn::Error::new(Span::call_site(), "no default declared").into_compile_error(),
                    Vec::new(),
                    vis.clone(),
                );
            };

            let var_name = &default_variant.ident;

            let pat = match &default_variant.fields {
                Fields::Named(fields) => {
                    let fs = fields.named.iter().map(|f| {
                        let name = &f.ident;
                        quote_spanned! { f.span() => #name }
                    });
                    quote!( { #(#fs),* } )
                }
                Fields::Unnamed(fields) => {
                    let fs = fields.unnamed.iter().enumerate().map(|(i, f)| {
                        let name = Ident::new(&format!("x{i}"), f.span());
                        quote_spanned! { f.span() => #name }
                    });
                    quote!( ( #(#fs),* ) )
                }
                Fields::Unit => quote!(),
            };

            let (expr, internal, mrv) = fields_are_default(&default_variant.fields, false, vis);

            let expr = quote!( match result { Self :: #var_name #pat => #expr , _ => false } );
            (expr, internal, mrv)
        }
        Data::Union(_) => (
            syn::Error::new(Span::call_site(), "this trait cannot be derived for unions")
                .into_compile_error(),
            Vec::new(),
            vis.clone(),
        ),
    }
}

/// If `with_result` is `true`, we are accessing `result`.
///
/// Else, this is a struct in an enum case. In the case of a tuple struct, assume that the
/// variables are named `x1 ... xn`.
fn fields_are_default(
    fields: &Fields,
    with_result: bool,
    vis: &Visibility,
) -> (TokenStream, Vec<TokenStream>, Visibility) {
    let mut internal_post = Vec::new();
    let mut most_restrictive_vis = vis.clone();

    match fields {
        Fields::Named(fields) => {
            let fs = fields.named.iter().filter_map(|f| {
                let name = &f.ident;
                if with_result {
                    let post_expr = quote_spanned! { f.span() =>
                        creusot_std::std::ops::FnExt::postcondition(::core::default::Default::default, (), result.#name)
                    };

                    let mrv = mem::replace(&mut most_restrictive_vis, Visibility::Inherited);
                    most_restrictive_vis = visibility::intersection(mrv, &f.vis);

                    // This takes care of structs where a field's visibility is greater than that
                    // of the struct
                    let effective_vis = visibility::intersection(f.vis.clone(), vis);
                    if effective_vis == *vis {
                        Some(post_expr)
                    } else {
                        internal_post.push(post_expr);
                        None
                    }
                } else {
                    Some(quote_spanned! { f.span() => creusot_std::std::ops::FnExt::postcondition(::core::default::Default::default, (), #name) })
                }
            });
            (quote! { true #(&& #fs)* }, internal_post, most_restrictive_vis)
        }
        Fields::Unnamed(fields) => {
            let fs = fields.unnamed.iter().enumerate().filter_map(|(i, f)| {
                if with_result {
                    let i = syn::LitInt::new(&format!("{i}"), f.span());
                    let post_expr = quote_spanned! { f.span() =>
                        creusot_std::std::ops::FnExt::postcondition(::core::default::Default::default, (), result.#i)
                    };

                    let mrv = mem::replace(&mut most_restrictive_vis, Visibility::Inherited);
                    most_restrictive_vis = visibility::intersection(mrv, &f.vis);

                    // This takes care of structs where a field's visibility is greater than that
                    // of the struct
                    let effective_vis = visibility::intersection(f.vis.clone(), vis);
                    if effective_vis == *vis {
                        Some(post_expr)
                    } else {
                        internal_post.push(post_expr);
                        None
                    }
                } else {
                    let name = Ident::new(&format!("x{i}"), f.span());
                    Some(quote_spanned! { f.span() => creusot_std::std::ops::FnExt::postcondition(::core::default::Default::default, (), #name) })
                }
            });
            (quote! { true #(&& #fs)* }, internal_post, most_restrictive_vis)
        }
        Fields::Unit => (quote!(true), internal_post, most_restrictive_vis),
    }
}

use super::{
    deep_model::uses_deep_model,
    visibility::{self, VisibilityExt},
};
use proc_macro2::{Ident, TokenStream};
use quote::{format_ident, quote, quote_spanned};
use std::mem;
use syn::{
    Data, DeriveInput, Fields, GenericParam, Generics, Index, Visibility, parse_macro_input,
    parse_quote, spanned::Spanned,
};

pub fn derive_clone(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    let input = parse_macro_input!(input as DeriveInput);

    let name = input.ident;

    let generics = add_trait_bounds(input.generics);
    let (impl_generics, ty_generics, where_clause) = generics.split_for_impl();

    let body = match clone(&name, &input.data) {
        Ok(b) => b,
        Err(e) => return e.into_compile_error().into(),
    };

    let internal = Ident::new("internal_clone_postcondition", proc_macro::Span::def_site().into());

    let (post, internal_exprs, vis) = match post(&name, &input.data, &input.vis) {
        Ok(p) => p,
        Err(e) => return e.into_compile_error().into(),
    };

    let deep_model_post = uses_deep_model(&input.attrs)
        .then(|| quote! {
            #[::creusot_std::macros::ensures(::creusot_std::model::DeepModel::deep_model(result) == ::creusot_std::model::DeepModel::deep_model(*self))]
        });

    let expanded = if internal_exprs.is_empty() {
        quote! {
            impl #impl_generics ::core::clone::Clone for #name #ty_generics #where_clause {
                #[::creusot_std::macros::ensures(#post)]
                #deep_model_post
                fn clone(&self) -> Self {
                    #body
                }
            }
        }
    } else {
        let transparency = vis.format_transparency();

        quote! {
            impl #impl_generics ::core::clone::Clone for #name #ty_generics #where_clause {
                #[::creusot_std::macros::ensures(#post)]
                #[::creusot_std::macros::ensures(self.#internal(result))]
                #deep_model_post
                fn clone(&self) -> Self {
                    #body
                }
            }

            impl #impl_generics #name #ty_generics #where_clause {
                #[::creusot_std::macros::logic(#transparency, inline, prophetic)]
                fn #internal(&self, result: Self) -> bool {
                    #(#internal_exprs) && *
                }
            }
        }
    };

    proc_macro::TokenStream::from(expanded)
}

fn add_trait_bounds(mut generics: Generics) -> Generics {
    for param in &mut generics.params {
        if let GenericParam::Type(ref mut type_param) = *param {
            type_param.bounds.push(parse_quote!(::core::clone::Clone));
        }
    }
    generics
}

fn clone(base_ident: &Ident, data: &Data) -> syn::Result<TokenStream> {
    match *data {
        Data::Struct(ref data) => match data.fields {
            Fields::Named(ref fields) => {
                let recurse = fields.named.iter().map(|f| {
                    let name = &f.ident;
                    quote_spanned! {f.span()=> #name: ::core::clone::Clone::clone(&self.#name) }
                });
                Ok(quote! { #base_ident { #(#recurse),*} })
            }
            Fields::Unnamed(ref fields) => {
                let recurse = fields.unnamed.iter().enumerate().map(|(i, f)| {
                    let index = Index::from(i);
                    quote_spanned! {f.span()=> ::core::clone::Clone::clone(&self.#index) }
                });
                Ok(quote! { #base_ident (#(#recurse),*) })
            }
            Fields::Unit => Ok(quote! { #base_ident }),
        },
        Data::Enum(ref data) => {
            let arms = data.variants.iter().map(|v| {
                let ident = &v.ident;
                match &v.fields {
                    Fields::Named(fields) => {
                        let ArmAcc {fields, body} = gen_match_arm(fields.named.iter());
                        quote! { #base_ident::#ident{#(#fields),* } => #base_ident::#ident{#(#body),* }}
                    }
                    Fields::Unnamed(fields) => {
                        let ArmAcc {fields, body} = gen_match_arm(fields.unnamed.iter());
                        quote! { #base_ident::#ident(#(#fields),*) => #base_ident::#ident(#(#body),* ) }
                    }
                    Fields::Unit => quote! {#base_ident::#ident => #base_ident::#ident},
                }
            });

            Ok(quote! {
                match self {
                    #(#arms),*
                }
            })
        }
        Data::Union(_) => {
            Err(syn::Error::new(base_ident.span(), "cannot derive `Clone` on a union"))
        }
    }
}

#[derive(Default)]
struct ArmAcc {
    fields: Vec<TokenStream>,
    body: Vec<TokenStream>,
}

fn gen_match_arm<'a, I: Iterator<Item = &'a syn::Field>>(fields: I) -> ArmAcc {
    let mut acc: ArmAcc = Default::default();
    for (i, field) in fields.enumerate() {
        let named = field.ident.is_some();
        let name_base = match &field.ident {
            Some(ident) => format_ident!("{}", ident),
            None => format_ident!("v{}", i),
        };
        let name_1 = format_ident!("{}_1", name_base);

        let call = quote!(::core::clone::Clone::clone(&#name_1));
        if named {
            acc.fields.push(quote!(#name_base: #name_1));
            acc.body.push(quote!(#name_base: #call));
        } else {
            acc.fields.push(quote!(#name_1));
            acc.body.push(quote!(#call));
        }
    }
    acc
}

fn post(
    base_ident: &Ident,
    data: &Data,
    vis: &syn::Visibility,
) -> syn::Result<(TokenStream, Vec<TokenStream>, syn::Visibility)> {
    let mut internal_post = Vec::new();
    let mut most_restrictive_vis = vis.clone();
    match *data {
        Data::Struct(ref data) => {
            let post = match data.fields {
                Fields::Named(ref fields) if fields.named.len() == 0 => {
                    quote! { true }
                }
                Fields::Named(ref fields) => {
                    let mut conjuncts = fields.named.iter().filter_map(|f| {
                        let name = &f.ident;
                        let ty = &f.ty;
                        let post_expr = quote_spanned! {f.span()=>
                            <#ty as ::core::clone::Clone>::clone.postcondition((&self.#name,), result.#name)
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
                    }).peekable();
                    if conjuncts.peek().is_some() {
                        quote! { #(#conjuncts) && * }
                    } else {
                        quote! { true }
                    }
                }
                Fields::Unnamed(ref fields) if fields.unnamed.len() == 0 => {
                    quote! { true }
                }
                Fields::Unnamed(ref fields) => {
                    let mut conjuncts = fields.unnamed.iter().enumerate().filter_map(|(i, f)| {
                        let index = Index::from(i);
                        let ty = &f.ty;
                        let post_expr = quote_spanned! {f.span()=>
                            <#ty as ::core::clone::Clone>::clone.postcondition((&self.#index,), result.#index)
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
                    }).peekable();
                    if conjuncts.peek().is_some() {
                        quote! { #(#conjuncts) && * }
                    } else {
                        quote! { true }
                    }
                }
                Fields::Unit => quote! { true },
            };
            Ok((post, internal_post, most_restrictive_vis))
        }
        Data::Enum(ref data) => {
            let arms = data.variants.iter().map(|v| {
                let ident = &v.ident;
                match &v.fields {
                    Fields::Named(fields) => {
                        let ArmAccPost{ fields, fields_r, body } = gen_match_arm_post(fields.named.iter());
                        quote! {
                            (#base_ident::#ident{#(#fields),*}, #base_ident::#ident{#(#fields_r),*})  =>
                                #(#body) && *
                        }
                    }
                    Fields::Unnamed(fields) => {
                        let ArmAccPost{ fields, fields_r, body } = gen_match_arm_post(fields.unnamed.iter());
                        quote!{
                            (#base_ident::#ident(#(#fields),*), #base_ident::#ident(#(#fields_r),*)) =>
                                #(#body) && *
                        }
                    }
                    Fields::Unit => quote! { (#base_ident::#ident, #base_ident::#ident) => true },
                }
            });

            let post = quote! {
                match (*self, result) {
                    #(#arms,)*
                    _ => false
                }
            };
            Ok((post, internal_post, most_restrictive_vis))
        }
        Data::Union(_) => {
            Err(syn::Error::new(base_ident.span(), "cannot derive `Clone` on a union"))
        }
    }
}

#[derive(Default)]
struct ArmAccPost {
    fields: Vec<TokenStream>,
    fields_r: Vec<TokenStream>,
    body: Vec<TokenStream>,
}

fn gen_match_arm_post<'a, I: Iterator<Item = &'a syn::Field>>(fields: I) -> ArmAccPost {
    let mut acc: ArmAccPost = Default::default();
    for (i, field) in fields.enumerate() {
        let named = field.ident.is_some();
        let name_base = match &field.ident {
            Some(ident) => format_ident!("{}", ident),
            None => format_ident!("v{}", i),
        };
        let name_1 = format_ident!("{}_1", name_base);
        let name_r = format_ident!("{}_r", name_base);
        let ty = &field.ty;

        acc.body.push(quote!(
            <#ty as ::core::clone::Clone>::clone.postcondition((&#name_1,), #name_r)
        ));
        if named {
            acc.fields.push(quote!(#name_base: #name_1));
            acc.fields_r.push(quote!(#name_base: #name_r));
        } else {
            acc.fields.push(quote!(#name_1));
            acc.fields_r.push(quote!(#name_r));
        }
    }
    acc
}

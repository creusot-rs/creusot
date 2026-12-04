use proc_macro2::{Ident, TokenStream};
use quote::{format_ident, quote, quote_spanned};
use syn::{
    Data, DeriveInput, Fields, GenericParam, Generics, Index, parse_macro_input, parse_quote,
    spanned::Spanned,
};

pub fn derive_hash(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    let input = parse_macro_input!(input as DeriveInput);

    let name = input.ident;

    let generics = add_trait_bounds(input.generics);
    let (impl_generics, ty_generics, where_clause) = generics.split_for_impl();

    let hash = match hash(&name, &input.data) {
        Ok(hash) => hash,
        Err(e) => return e.into_compile_error().into(),
    };

    let expanded = quote! {
        impl #impl_generics ::core::hash::Hash for #name #ty_generics #where_clause {
            #[::creusot_std::macros::ensures(::creusot_std::std::hash::HasherSpec::hashing_state(^hasher) == self.hash_log(::creusot_std::std::hash::HasherSpec::hashing_state(*hasher)))]
            fn hash<__H: Hasher + HasherSpec>(&self, hasher: &mut __H) {
                #hash
            }
        }
    };

    proc_macro::TokenStream::from(expanded)
}

fn add_trait_bounds(mut generics: Generics) -> Generics {
    for param in &mut generics.params {
        if let GenericParam::Type(ref mut type_param) = *param {
            type_param.bounds.push(parse_quote!(::core::hash::Hash));
            type_param.bounds.push(parse_quote!(::creusot_std::std::hash::HashSpec));
        }
    }
    generics
}

fn hash(base_ident: &Ident, data: &Data) -> syn::Result<TokenStream> {
    match *data {
        Data::Struct(ref data) => Ok(match data.fields {
            Fields::Named(ref fields) => {
                let recurse = fields.named.iter().map(|f| {
                    let name = &f.ident;
                    quote_spanned! {f.span()=> ::core::hash::Hash::hash(&self.#name, hasher); }
                });
                quote! {
                    #(#recurse)*
                }
            }
            Fields::Unnamed(ref fields) => {
                let recurse = fields.unnamed.iter().enumerate().map(|(i, f)| {
                    let index = Index::from(i);
                    quote_spanned! {f.span()=> ::core::hash::Hash::hash(&self.#index, hasher); }
                });
                quote! { #(#recurse)* }
            }
            Fields::Unit => {
                quote!()
            }
        }),
        Data::Enum(ref data) => {
            if data.variants.is_empty() {
                return Ok(quote! { match *self {} });
            }
            let arms = data.variants.iter().map(|v| {
                let ident = &v.ident;
                match &v.fields {
                    Fields::Named(fields) => {
                        let arm = gen_match_arm(fields.named.iter());
                        let fields = arm.pattern;
                        let body = arm.body;
                        quote! { #base_ident::#ident{#(#fields),* } => #body }
                    }
                    Fields::Unnamed(fields) => {
                        let arm = gen_match_arm(fields.unnamed.iter());
                        let fields = arm.pattern;
                        let body = arm.body;
                        quote! { #base_ident::#ident(#(#fields),*) => #body }
                    }
                    Fields::Unit => quote! {#base_ident::#ident => ()},
                }
            });

            Ok(quote! {
                ::core::hash::Hash::hash(&::core::intrinsics::discriminant_value(&self), hasher);
                match self {
                    #(#arms),*
                }
            })
        }
        Data::Union(_) => {
            Err(syn::Error::new(base_ident.span(), "cannot derive `Hash` on a union"))
        }
    }
}

struct ArmAcc {
    pattern: Vec<TokenStream>,
    body: TokenStream,
}

fn gen_match_arm<'a, I: Iterator<Item = &'a syn::Field>>(fields: I) -> ArmAcc {
    let mut acc = ArmAcc { pattern: Vec::new(), body: quote!(true) };

    for (i, field) in fields.enumerate() {
        let named = field.ident.is_some();
        let name = match &field.ident {
            Some(ident) => ident.clone(),
            None => format_ident!("v{}", i),
        };

        let hash_expr = quote!(::core::hash::Hash::hash(&self.#name, hasher););

        let body = acc.body;
        acc.body = quote! { #hash_expr #body };
        if named {
            acc.pattern.push(quote!(#name: #name));
        } else {
            acc.pattern.push(quote!(#name));
        }
    }

    acc
}

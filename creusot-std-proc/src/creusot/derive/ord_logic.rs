use super::deep_model::is_deep_model_ty;
use crate::common::derive::add_ord_logic_bounds;
use proc_macro2::{Ident, TokenStream};
use quote::quote;
use syn::{Data, DeriveInput, Field, Generics, parse_macro_input, parse_quote};

pub fn derive_ord_logic(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    let input = parse_macro_input!(input as DeriveInput);

    derive_ord_logic_parsed(input.ident, input.generics, input.data, is_deep_model_ty(&input.attrs))
}

pub fn derive_ord_logic_parsed(
    name: Ident,
    generics: Generics,
    data: Data,
    deep_model: bool,
) -> proc_macro::TokenStream {
    let generics = add_ord_logic_bounds(
        generics,
        deep_model,
        parse_quote!(::creusot_std::logic::ord::OrdLogic),
    );
    let (impl_generics, ty_generics, where_clause) = generics.split_for_impl();

    fn instantiate_law(fields: &syn::Fields) -> impl Iterator<Item = TokenStream> {
        fields.iter().map(|Field { ty, .. }| {
            quote! {
                let _ = <#ty as ::creusot_std::logic::ord::OrdLogic>::lt_log_total;
            }
        })
    }

    let laws = match data {
        Data::Struct(data) => instantiate_law(&data.fields).collect::<Vec<_>>(),
        Data::Enum(data) => {
            data.variants.iter().flat_map(|variant| instantiate_law(&variant.fields)).collect()
        }
        Data::Union(_) => {
            return syn::Error::new(name.span(), "cannot derive `Ord` on a union")
                .into_compile_error()
                .into();
        }
    };

    let expanded = quote! {
        impl #impl_generics ::creusot_std::logic::ord::OrdLogic for #name #ty_generics #where_clause {
            #[::creusot_std::macros::logic(law)]
            #[::creusot_std::macros::ensures(self < other || self == other || other < self)]
            fn lt_log_total(self, other: Self) {
                #(#laws)*
            }
        }
    };
    proc_macro::TokenStream::from(expanded)
}

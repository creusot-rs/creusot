use proc_macro2::{Ident, TokenStream};
use quote::{quote, quote_spanned};
use syn::{
    Data, Error, Expr, ExprLit, Fields, GenericParam, Generics, Lit, Meta, MetaNameValue, Path,
    Token, parse_quote, punctuated::Punctuated, spanned::Spanned,
};

pub fn parse_deep_model_ty_attr(m: &Meta) -> syn::Result<DeepModelTyAttr> {
    match m {
        Meta::NameValue(MetaNameValue {
            value: Expr::Lit(ExprLit { lit: Lit::Str(l), .. }),
            ..
        }) => {
            let token = l.value();
            Ok(DeepModelTyAttr::Path(syn::parse_str(&token)?))
        }
        Meta::List(list) => {
            let nested: Meta = list.parse_args()?;

            let derives = match nested {
                Meta::List(list) if list.path.is_ident("derive") => {
                    list.parse_args_with(Punctuated::<Path, Token![,]>::parse_terminated)?
                }
                other => {
                    return Err(Error::new_spanned(other, "only derive(...) is currently allowed"));
                }
            };

            Ok(DeepModelTyAttr::Derives(derives))
        }
        Meta::NameValue(MetaNameValue { value, .. }) => {
            Err(Error::new(value.span(), "expected a literal"))
        }
        Meta::Path(_) => {
            let msg = "expected `= \"path::to::YourDeepModel\"` following the attribute name";
            Err(Error::new(m.span(), msg))
        }
    }
}

pub enum DeepModelTyAttr {
    // FIXME: `TypePath` should be used instead of `Path` however it causes problems when
    // constructing the type because of unstable feature
    // https://github.com/rust-lang/rust/issues/86935. The stabilization seems to be just around the
    // corner, so this can be changed afterwards.
    Path(Path),
    Derives(Punctuated<Path, Token![,]>),
}

pub fn add_deep_model_bounds(mut generics: Generics) -> Generics {
    for param in &mut generics.params {
        if let GenericParam::Type(ref mut type_param) = *param {
            type_param.bounds.push(parse_quote!(::creusot_std::model::DeepModel));
        }
    }
    generics
}

fn deep_model_ty_fields(fields: &Fields) -> TokenStream {
    match fields {
        Fields::Named(fields) => {
            let recurse = fields.named.iter().map(|f| {
                let name = &f.ident;
                let ty = &f.ty;
                let vis = &f.vis;
                quote_spanned! {f.span()=>
                    #vis #name: < #ty as ::creusot_std::model::DeepModel> :: DeepModelTy
                }
            });
            quote! {
                 { #(#recurse),*}
            }
        }
        Fields::Unnamed(fields) => {
            let recurse = fields.unnamed.iter().map(|f| {
                let ty = &f.ty;
                let vis = &f.vis;
                quote_spanned! {f.span()=>
                   #vis < #ty as ::creusot_std::model::DeepModel> :: DeepModelTy
                }
            });
            quote! {
                 (#(#recurse),*)
            }
        }
        Fields::Unit => quote! {},
    }
}

/// Definition of the deep model type, without its attributes and its visibility
pub fn deep_model_ty(
    base_ident: &Ident,
    generics: &Generics,
    data: &Data,
) -> syn::Result<TokenStream> {
    match data {
        Data::Struct(data) => {
            let semi_colon = data.semi_token;
            let data = deep_model_ty_fields(&data.fields);
            Ok(quote! { struct #base_ident #generics #data #semi_colon })
        }
        Data::Enum(data) => {
            let arms = data.variants.iter().map(|v| {
                let ident = &v.ident;
                let fields = deep_model_ty_fields(&v.fields);
                match &v.discriminant {
                    Some((token, val)) => quote! { #ident #fields #token #val },
                    None => quote! { #ident #fields },
                }
            });

            Ok(quote! {
                enum #base_ident #generics {
                    #(#arms),*
                }
            })
        }
        Data::Union(_) => {
            Err(syn::Error::new(base_ident.span(), "cannot derive `DeepModel` on a union"))
        }
    }
}

pub fn add_ord_logic_bounds(mut generics: Generics, deep_model: bool, trait_: Path) -> Generics {
    let mut where_clause = generics.where_clause.take().unwrap_or_else(|| parse_quote!(where));

    for param in &mut generics.params {
        if let GenericParam::Type(type_param) = param {
            if deep_model {
                type_param.bounds.push(parse_quote!(::creusot_std::model::DeepModel));

                let ident = &type_param.ident;
                where_clause.predicates.push(parse_quote!(
                    <#ident as ::creusot_std::model::DeepModel>::DeepModelTy: #trait_
                ));
            } else {
                type_param.bounds.push(parse_quote!(#trait_));
            }
        }
    }

    generics.where_clause = Some(where_clause);
    generics
}

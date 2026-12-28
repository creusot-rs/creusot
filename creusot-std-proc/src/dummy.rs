use crate::common::{
    ContractSubject, GhostLet,
    derive::{
        DeepModelTyAttr, add_deep_model_bounds, add_ord_logic_bounds, deep_model_ty,
        parse_deep_model_ty_attr,
    },
    ghost_int_lit_suffix,
};
use proc_macro::TokenStream as TS1;
use proc_macro2::{Ident, TokenStream, TokenTree};
use quote::{ToTokens as _, format_ident, quote};
use std::collections::HashSet;
use syn::{
    Block, DeriveInput, Path, Stmt, parse_macro_input, parse_quote, parse_quote_spanned,
    visit::{self, Visit},
    visit_mut::VisitMut,
};

// #[proc_macro]

pub fn pearlite(_: TS1) -> TS1 {
    TS1::new()
}

pub fn proof_assert(_: TS1) -> TS1 {
    quote::quote! { {} }.into()
}

pub fn snapshot(_: TS1) -> TS1 {
    quote::quote! { ::creusot_std::snapshot::Snapshot::from_fn(|| panic!() ) }.into()
}

pub fn declare_namespace(_: TS1) -> TS1 {
    TS1::new()
}

pub fn ghost(body: TS1) -> TS1 {
    let group = proc_macro2::Group::new(proc_macro2::Delimiter::Brace, body.into());
    let body = ghost_int_lit_suffix(group.into_token_stream()).into();
    let mut body = parse_macro_input!(body as Block);
    DeleteInvariants.visit_block_mut(&mut body);
    quote::quote! { if false {
        ::creusot_std::ghost::Ghost::new({ #body })
    } else {
        ::creusot_std::ghost::Ghost::conjure()
    } }
    .into()
}

pub fn ghost_let(body: TS1) -> TS1 {
    let body = ghost_int_lit_suffix(proc_macro2::TokenStream::from(body)).into();
    let GhostLet { mutability, var, mut body } = parse_macro_input!(body);
    DeleteInvariants.visit_expr_mut(&mut body);
    quote::quote! { let #mutability #var = if false {
        ::creusot_std::ghost::Ghost::new(#body)
    } else {
        ::creusot_std::ghost::Ghost::conjure()
    }; }
    .into()
}

pub fn requires(attr: TS1, tokens: TS1) -> TS1 {
    contract(attr, tokens)
}

pub fn ensures(attr: TS1, tokens: TS1) -> TS1 {
    contract(attr, tokens)
}

fn contract(attr: TS1, tokens: TS1) -> TS1 {
    let mut item = syn::parse_macro_input!(tokens as ContractSubject);
    if let ContractSubject::FnOrMethod(f) = &mut item
        && let Some(body) = &mut f.body
    {
        use_params_of_contract(&f.sig, attr.into(), body);
    }
    delete_invariants(&mut item);
    TS1::from(item.into_token_stream())
}

/// Add `let _ = x;` at the start of `body` for each parameter `x` mentioned in `contract`.
///
/// We approximate the parameters used by a contract syntactically: an identifier in the contract
/// is a use of a parameter if it has the same name.
/// Errors in this approximation are harmless: since `let _ = x;` uses the identifier of the parameter
/// itself, it always compiles; at worst, a warning is hidden or kept.
fn use_params_of_contract(sig: &syn::Signature, contract: TokenStream, body: &mut Block) {
    struct Params(Vec<Ident>);
    impl<'ast> Visit<'ast> for Params {
        fn visit_pat_ident(&mut self, pat: &'ast syn::PatIdent) {
            self.0.push(pat.ident.clone());
            visit::visit_pat_ident(self, pat)
        }
    }
    let mut params = Params(Vec::new());
    for arg in &sig.inputs {
        if let syn::FnArg::Typed(arg) = arg {
            params.visit_pat(&arg.pat)
        }
    }
    let mut idents = HashSet::new();
    variable_idents(contract, &mut idents);
    let uses = params.0.into_iter().filter(|param| idents.contains(param)).map(|param| -> Stmt {
        parse_quote_spanned! { param.span() => let _ = #param; }
    });
    body.stmts.splice(0..0, uses);
}

/// Collect the identifiers of `tokens` that may be variables: this excludes, e.g., field and
/// method names, macro names, and the last segment of paths.
fn variable_idents(tokens: TokenStream, idents: &mut HashSet<Ident>) {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    let is_punct = |i, c| matches!(tokens.get(i), Some(TokenTree::Punct(p)) if p.as_char() == c);
    for (i, token) in tokens.iter().enumerate() {
        match token {
            TokenTree::Group(group) => variable_idents(group.stream(), idents),
            TokenTree::Ident(ident) => {
                let after_dot = i >= 1 && is_punct(i - 1, '.');
                let after_path_sep = i >= 2 && is_punct(i - 2, ':') && is_punct(i - 1, ':');
                if !(after_dot || after_path_sep || is_punct(i + 1, ':') || is_punct(i + 1, '!')) {
                    idents.insert(ident.clone());
                }
            }
            TokenTree::Punct(_) | TokenTree::Literal(_) => {}
        }
    }
}

pub fn logic_alias(_: TS1, tokens: TS1) -> TS1 {
    tokens
}

pub fn prophetic_alias(_: TS1, tokens: TS1) -> TS1 {
    tokens
}

pub fn variant(_: TS1, tokens: TS1) -> TS1 {
    tokens
}

pub fn invariant(_: TS1, tokens: TS1) -> TS1 {
    tokens
}

pub fn check(_: TS1, tokens: TS1) -> TS1 {
    tokens
}

pub fn logic(_: TS1, _: TS1) -> TS1 {
    TS1::new()
}

pub fn trusted(_: TS1, tokens: TS1) -> TS1 {
    tokens
}

pub fn opaque(_: TS1, tokens: TS1) -> TS1 {
    tokens
}

pub fn intrinsic(_: TS1, tokens: TS1) -> TS1 {
    tokens
}

pub fn builtin(_: TS1, tokens: TS1) -> TS1 {
    tokens
}

pub fn unspecified(_: TS1, tokens: TS1) -> TS1 {
    tokens
}

pub fn extern_spec(_: TS1) -> TS1 {
    TS1::new()
}

pub fn maintains(_: TS1, tokens: TS1) -> TS1 {
    tokens
}

pub fn erasure(_: TS1, tokens: TS1) -> TS1 {
    tokens
}

pub fn erase(_: TS1) -> TS1 {
    TS1::new()
}

pub fn open_inv_result(_: TS1, tokens: TS1) -> TS1 {
    tokens
}

pub fn bitwise_proof(_: TS1, tokens: TS1) -> TS1 {
    tokens
}

pub fn constant(_: TS1, tokens: TS1) -> TS1 {
    tokens
}

/// Generate the same impl as with Creusot, without the logic function.
pub fn derive_deep_model(tokens: TS1) -> TS1 {
    let input = parse_macro_input!(tokens as DeriveInput);
    let name = &input.ident;
    let generics = add_deep_model_bounds(input.generics);
    let (impl_generics, ty_generics, where_clause) = generics.split_for_impl();

    let mut ty_name = None;
    let mut derives = Vec::new();
    for attr in input.attrs.iter().filter(|attr| attr.path().is_ident("DeepModelTy")) {
        match parse_deep_model_ty_attr(&attr.meta) {
            Ok(DeepModelTyAttr::Path(path)) => ty_name = Some(path),
            Ok(DeepModelTyAttr::Derives(paths)) => derives.push(paths),
            Err(e) => return e.into_compile_error().into(),
        }
    }

    let (ty_name, ty) = match ty_name {
        Some(ty_name) => (ty_name, None),
        None => {
            let ident = format_ident!("{}DeepModel", name);
            let ty = match deep_model_ty(&ident, &generics, &input.data) {
                Ok(ty) => ty,
                Err(e) => return e.into_compile_error().into(),
            };
            let bounds_attr = (!derives.is_empty()).then_some(quote!(#[DeepModelTy_bounds]));
            let vis = &input.vis;
            (ident.into(), Some(quote! { #(#[derive(#derives)])* #bounds_attr #vis #ty }))
        }
    };

    // `Span::def_site` is unstable, so we use a block to hide the name of the deep model type.
    quote! {
        #[allow(unused, nonstandard_style, missing_docs)]
        const _: () = {
            #ty

            impl #impl_generics ::creusot_std::model::DeepModel for #name #ty_generics #where_clause {
                type DeepModelTy = #ty_name #ty_generics;
            }
        };
    }
    .into()
}

pub fn derive_partial_ord_logic(tokens: TS1) -> TS1 {
    derive_ord_trait(tokens, parse_quote!(::creusot_std::logic::ord::PartialOrdLogic))
}

pub fn derive_ord_logic(tokens: TS1) -> TS1 {
    derive_ord_trait(tokens, parse_quote!(::creusot_std::logic::ord::OrdLogic))
}

fn derive_ord_trait(tokens: TS1, trait_: Path) -> TS1 {
    let input = parse_macro_input!(tokens as DeriveInput);
    let name = &input.ident;
    let deep_model = input.attrs.iter().any(|attr| attr.path().is_ident("DeepModelTy_bounds"));
    let generics = add_ord_logic_bounds(input.generics, deep_model, trait_.clone());
    let (impl_generics, ty_generics, where_clause) = generics.split_for_impl();
    quote! { impl #impl_generics #trait_ for #name #ty_generics #where_clause {} }.into()
}

/// Visitor to delete all `#[invariant]` and `#[creusot_std::invariant]`
/// attributes on loops.
struct DeleteInvariants;

impl VisitMut for DeleteInvariants {
    fn visit_expr_for_loop_mut(&mut self, i: &mut syn::ExprForLoop) {
        delete_invariants_attrs(&mut i.attrs);
        syn::visit_mut::visit_expr_for_loop_mut(self, i)
    }

    fn visit_expr_while_mut(&mut self, i: &mut syn::ExprWhile) {
        delete_invariants_attrs(&mut i.attrs);
        syn::visit_mut::visit_expr_while_mut(self, i)
    }

    fn visit_expr_loop_mut(&mut self, i: &mut syn::ExprLoop) {
        delete_invariants_attrs(&mut i.attrs);
        syn::visit_mut::visit_expr_loop_mut(self, i)
    }

    fn visit_expr_macro_mut(&mut self, i: &mut syn::ExprMacro) {
        delete_trusted_attrs(&mut i.attrs);
        syn::visit_mut::visit_expr_macro_mut(self, i)
    }

    fn visit_stmt_macro_mut(&mut self, i: &mut syn::StmtMacro) {
        delete_trusted_attrs(&mut i.attrs);
        syn::visit_mut::visit_stmt_macro_mut(self, i)
    }
}

// `invariant` or `creusot_std::invariant` or `::creusot_std::invariant`
fn is(name: &str, path: &syn::Path) -> bool {
    path.is_ident(name) || is_qualified(name, path)
}

fn is_qualified(name: &str, path: &syn::Path) -> bool {
    let mut segments = path.segments.iter();
    if let Some(first) = segments.next()
        && let Some(second) = segments.next()
    {
        return first.ident == "creusot_std" && second.ident == name;
    }
    false
}

fn delete_invariants_attrs(attrs: &mut Vec<syn::Attribute>) {
    attrs.retain(|attr| {
        if let syn::Meta::List(meta) = &attr.meta {
            !(is("invariant", &meta.path) || is("variant", &meta.path))
        } else {
            true
        }
    });
}

fn delete_trusted_attrs(attrs: &mut Vec<syn::Attribute>) {
    attrs.retain(
        |attr| {
            if let syn::Meta::Path(path) = &attr.meta { !is("trusted", &path) } else { true }
        },
    )
}

fn delete_invariants(item: &mut ContractSubject) {
    use ContractSubject::*;
    match item {
        FnOrMethod(fn_or_method) => {
            fn_or_method.body.iter_mut().for_each(|body| DeleteInvariants.visit_block_mut(body));
        }
        Closure(expr) => DeleteInvariants.visit_expr_closure_mut(expr),
        Const(item) => DeleteInvariants.visit_expr_mut(&mut item.expr),
    }
}

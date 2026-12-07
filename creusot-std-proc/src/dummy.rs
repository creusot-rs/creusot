use crate::common::{ContractSubject, GhostLet, ghost_int_lit_suffix};
use proc_macro::TokenStream as TS1;
use proc_macro2::{Ident, TokenStream, TokenTree};
use quote::ToTokens as _;
use std::collections::HashSet;
use syn::{
    Block, Stmt, parse_macro_input, parse_quote_spanned,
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
pub fn derive_deep_model(_: TS1) -> TS1 {
    TS1::new()
}
pub fn derive_partial_ord_logic(_: TS1) -> TS1 {
    TS1::new()
}
pub fn derive_ord_logic(_: TS1) -> TS1 {
    TS1::new()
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

//! Defines all the internal creusot attributes.

use crate::ctx::{HasTyCtxt as _, TranslationCtx};
use rustc_ast::{
    AttrKind, LitKind, MetaItemInner, Param, ast,
    token::TokenKind,
    tokenstream::{TokenStream, TokenTree},
};
use rustc_attr_ir::{AttrArgs, AttrItem, Attribute};
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::ty::TyCtxt;
use rustc_span::{Span, Symbol};
use why3::{
    Name,
    declaration::{Attribute as WAttribute, Meta, MetaArg, MetaIdent},
};

/// Helper macro, converts `creusot::foo::bar` into `["creusot", "foo", "bar"]`.
macro_rules! path_to_str {
    ([ :: $($p:tt)* ] ; [ $($acc:expr,)* ]) => {
        path_to_str!([ $($p)* ] ; [ $($acc,)* ])
    };
    ([ $x:tt $($p:tt)* ] ; [ $($acc:expr,)* ]) => {
        path_to_str!([ $($p)* ] ; [ $($acc,)* stringify!($x), ])
    };
    ([ ] ; [ $($acc:expr,)* ]) => { [$($acc),*] };
    ($($p:tt)*) => { path_to_str!([ $($p)* ] ; []) };
}

macro_rules! attribute_functions {
    (
        $(
            $($not:ident)? [ $($p:tt)* ] => $fn_name:ident
        )+
    ) => {
        $(
            #[doc = concat!("Detect if `def_id` has the attribute `", stringify!($($p)*), "`")]
            pub(crate) fn $fn_name(tcx: TyCtxt, def_id: DefId) -> bool {
                let path = &path_to_str!($($p)*);
                let has_attr = get_attr(tcx, def_id, path).is_some();
                attribute_functions!(@negate $($not)? has_attr)
            }
        )+
    };
    (@negate $has_attr:ident) => { $has_attr };
    (@negate $not:ident $has_attr:ident) => { ! $has_attr };
}

attribute_functions! {
    [creusot::no_translate]                     => is_no_translate
    [creusot::spec]                             => is_spec
    [creusot::spec::erasure]                    => is_erasure
    [creusot::spec::erasure_type]               => is_erasure_type
    [creusot::spec::erasure_fn]                 => is_erasure_fn
    [creusot::spec::invariant]                  => is_invariant
    [creusot::spec::variant]                    => is_variant
    [creusot::spec::unspecified]                => is_unspecified
    [creusot::spec::variant::loop_]             => is_loop_variant
    [creusot::before_loop]                      => is_before_loop
    [creusot::spec::assert]                     => is_assertion
    [creusot::spec::snapshot]                   => is_snapshot_closure
    [creusot::logic_closure]                    => is_logic_closure // marks `forall`, `exists`, and mappings
    [creusot::decl::logic]                      => is_logic
    [creusot::decl::logic::prophetic]           => is_prophetic
    [creusot::decl::logic::sealed]              => is_sealed
    [creusot::decl::logic::law]                 => is_law
    [creusot::decl::logic::inline]              => is_inline
    [creusot::decl::opaque]                     => is_opaque
    [creusot::decl::trusted]                    => is_trusted
    [creusot::decl::trusted_ghost]              => is_trusted_ghost
    [creusot::decl::trusted_terminates]         => is_trusted_terminates
    [creusot::decl::new_namespace]              => is_new_namespace
    [creusot::decl::open_inv_result]            => is_open_inv_result
    [creusot::decl::private_alias]              => is_private_alias
    [creusot::extern_spec]                      => is_extern_spec
    [creusot::extern_type]                      => is_extern_type
    [creusot::trusted_trivial_if_param_trivial] => is_trivial_if_param_trivial
    [creusot::clause::variant]                  => has_variant_clause
    [creusot::clause::check_terminates]         => is_check_terminates
    [creusot::clause::check_ghost]              => is_check_ghost
    [creusot::bitwise]                          => is_bitwise
    [creusot::builtin_ascription]               => is_builtin_ascription
    [creusot::eval_constant]                    => is_eval_constant
}

pub(crate) fn get_invariant_expl(tcx: TyCtxt, def_id: DefId) -> Option<String> {
    get_attr(tcx, def_id, &["creusot", "spec", "invariant"]).map(|a| value_str(a).as_str().into())
}

pub(crate) fn is_pearlite(tcx: TyCtxt, def_id: DefId) -> bool {
    is_spec(tcx, def_id)
        || is_logic_closure(tcx, def_id)
        || is_logic(tcx, def_id)
        || is_assertion(tcx, def_id)
        || is_snapshot_closure(tcx, def_id)
}

/// Get the string on the right of `creusot::builtin = ...`
pub(crate) fn get_builtin(tcx: TyCtxt, def_id: DefId) -> Option<Symbol> {
    if !matches!(
        tcx.def_kind(def_id),
        DefKind::Fn
            | DefKind::AssocFn
            | DefKind::AssocConst { .. }
            | DefKind::Const { .. }
            | DefKind::Struct
            | DefKind::Enum
            | DefKind::Union
    ) {
        return None;
    }

    let a = get_attr(tcx, def_id, &["creusot", "builtin"])?;
    Some(value_str(a))
}

pub(crate) fn get_intrinsic(tcx: TyCtxt, def_id: DefId) -> Option<Symbol> {
    Some(value_str(get_attr(tcx, def_id, &["creusot", "intrinsic"])?))
}

pub(crate) fn opacity_witness_name(tcx: TyCtxt, def_id: DefId) -> Option<Symbol> {
    get_attr(tcx, def_id, &["creusot", "clause", "open"]).map(|a| value_str(a))
}

pub(crate) fn indirect_witness_name(tcx: TyCtxt, def_id: DefId) -> Option<Symbol> {
    get_attr(tcx, def_id, &["creusot", "clause", "indirect"]).map(|a| value_str(a))
}

pub(crate) fn why3_attrs(tcx: TyCtxt, def_id: DefId) -> Vec<WAttribute> {
    get_attrs(tcx, def_id, &["creusot", "why3_attr"])
        .into_iter()
        .map(|a| WAttribute::Attr(value_str(a).as_str().into()))
        .collect()
}

fn value_str(attr: &AttrItem) -> Symbol {
    if let AttrArgs::Eq { expr, .. } = attr.args { expr.value_as_str().unwrap() } else { panic!() }
}

pub(crate) fn why3_metas(
    tcx: TyCtxt,
    def_id: DefId,
    ident: why3::Ident,
) -> impl Iterator<Item = Meta> {
    get_attrs(tcx, def_id, &["creusot", "why3_meta"]).into_iter().map(move |a| {
        let span = a.span;
        let crash = || {
            tcx.crash_and_error(
                span,
                "Invalid creusot::why3_meta attribute: missing arguments".to_string(),
            )
        };
        let AttrArgs::Delimited(ref d) = a.args else { crash() };
        let Some(items) = ast::MetaItemKind::list_from_tokens(d.tokens.clone()) else { crash() };
        tokenstream_to_meta(tcx, span, ident, items.iter())
    })
}

fn tokenstream_to_meta<'a>(
    tcx: TyCtxt,
    span: Span,
    ident: why3::Ident,
    mut ts: impl Iterator<Item = &'a MetaItemInner>,
) -> Meta {
    let name = {
        let Some(LitKind::Str(name, _)) = ts.next().and_then(|item| item.lit().map(|lit| lit.kind))
        else {
            tcx.crash_and_error(span, "Invalid creusot::why3_meta attribute, missing name.\nExpected #[creusot::why3_meta(\"name\", ...)]")
        };
        MetaIdent(name.as_str().into())
    };
    let mut args = Vec::new();
    for token in ts {
        if let Some(name) = token.name() {
            if name.as_str() == "self" {
                args.push(MetaArg::Name(Name::local(ident)))
            } else {
                args.push(MetaArg::Keyword(name.as_str().into()));
            }
        } else if let Some(LitKind::Str(string, _)) = token.lit().map(|lit| &lit.kind) {
            args.push(MetaArg::String(string.as_str().into()))
        } else {
            tcx.crash_and_error(span, format!("Invalid creusot::why3_meta attribute argument: {token:?}\nExpected #[creusot::why3_meta(\"name\", arg1, ...)] where each arg is an identifier, self, or a string literal."));
        };
    }
    let args = args.into();
    Meta { name, args }
}

pub(crate) enum ErasureKind {
    /// `#[creusot::spec::erasure(_)]` (from `#[erasure(_)]`)
    Ghost,
    /// `#[creusot::spec::erasure(path)]` (from `#[erasure(private path)]`)
    Private(Vec<Symbol>),
    /// `#[creusot::spec::erasure]` (from `#[erasure(path)]`)
    Parent,
}

pub(crate) fn get_erasure(tcx: TyCtxt, def_id: DefId) -> Option<ErasureKind> {
    let attr = get_attrs(tcx, def_id, &["creusot", "spec", "erasure"]).pop()?;
    match &attr.args {
        AttrArgs::Delimited(args) => Some(parse_erasure_arg(tcx, def_id, &args.tokens)),
        AttrArgs::Empty => Some(ErasureKind::Parent),
        _ => tcx.crash_and_error(tcx.def_span(def_id), "Bad #[erasure] attribute"),
    }
}

fn parse_erasure_arg(tcx: TyCtxt, def_id: DefId, tokens: &TokenStream) -> ErasureKind {
    let crash = || tcx.crash_and_error(tcx.def_span(def_id), "Bad #[erasure] attribute");
    if tokens.len() == 1
        && let TokenTree::Token(token, _) = tokens.get(0).unwrap()
        && let TokenKind::Ident(sym, _) = token.kind
        && sym.as_str() == "_"
    {
        return ErasureKind::Ghost;
    }
    ErasureKind::Private(
        tokens
            .iter()
            .filter_map(|token| {
                let TokenTree::Token(token, _) = token else { crash() };
                match token.kind {
                    TokenKind::PathSep => None,
                    TokenKind::Ident(name, _) => Some(name),
                    _ => crash(),
                }
            })
            .collect(),
    )
}

pub(crate) fn creusot_clause_attrs<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    clause: &str,
) -> impl Iterator<Item = &'tcx AttrArgs> {
    // Attributes are given in reverse order. So we need to rever the list of
    // attributes to make sure requires/ensures clauses appear in the same
    // order in WhyML code as they appear in Rust code.
    get_attrs(tcx, def_id, &["creusot", "clause", clause]).into_iter().rev().map(|a| &a.args)
}

pub(crate) fn get_creusot_item(tcx: TyCtxt, def_id: DefId) -> Option<Symbol> {
    Some(value_str(get_attr(tcx, def_id, &["creusot", "item"])?))
}

pub(crate) fn is_open_inv_param(tcx: TyCtxt, p: &Param) -> bool {
    let mut found = false;
    for a in &p.attrs {
        // Skip doc comments, as well as the synthetic attributes left behind by the expansion of
        // `#[cfg]` and `#[cfg_attr]`.
        let AttrKind::Normal(normal) = &a.kind else {
            continue;
        };
        let item = &normal.item;

        if item.path.segments.len() != 2 {
            continue;
        }

        if item
            .path
            .segments
            .iter()
            .zip(&["creusot", "open_inv"])
            .all(|(seg, s)| seg.ident.as_str() == *s)
        {
            if found {
                tcx.dcx().span_fatal(a.span, "Unexpected duplicate attribute.".to_string())
            }

            found = true
        }
    }

    found
}

pub(crate) fn get_trusted_positive(tcx: TyCtxt, def_id: DefId) -> Option<Vec<Symbol>> {
    let attr = get_attrs(tcx, def_id, &["creusot", "decl", "trusted_positive"]).pop()?;
    match &attr.args {
        AttrArgs::Delimited(args) => Some(parse_trusted_positive(&args.tokens)),
        _ => tcx.crash_and_error(tcx.def_span(def_id), "Bad #[trusted_positive] attribute"),
    }
}

fn parse_trusted_positive(tokens: &TokenStream) -> Vec<Symbol> {
    let mut params = Vec::new();
    for token in tokens.iter() {
        let TokenTree::Token(token, _) = token else {
            continue;
        };
        let TokenKind::Ident(sym, _) = token.kind else {
            continue;
        };
        params.push(sym)
    }
    params
}

/// Check whether `attr` is a tool attribute with the given path.
pub(crate) fn tool_attr_path_matches(attr: &Attribute, path: &[&str]) -> bool {
    matches!(attr, Attribute::Tool { item, .. }
        if item.path.segments.iter().map(Symbol::as_str).eq(path.iter().copied()))
}

fn get_attrs<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, path: &[&str]) -> Vec<&'tcx AttrItem> {
    let path = path.iter().map(|s| Symbol::intern(s)).collect::<Vec<_>>();
    #[expect(deprecated, reason = "not actually deprecated for unparsed tool attributes")]
    let attrs = tcx.get_all_attrs(def_id);
    attrs
        .into_iter()
        .filter_map(|attr| {
            if let Attribute::Tool { item: u, .. } = attr
                && u.path.segments.iter().eq(&path)
            {
                Some(&**u)
            } else {
                None
            }
        })
        .collect::<Vec<_>>()
}

fn get_attr<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, path: &[&str]) -> Option<&'tcx AttrItem> {
    let matched = get_attrs(tcx, def_id, path);
    match matched.len() {
        0 => None,
        1 => Some(matched[0]),
        _ => tcx.dcx().span_fatal(matched[0].span, "Unexpected duplicate attribute.".to_string()),
    }
}

pub(crate) fn has_logic_alias(ctx: &TranslationCtx, def_id: DefId) -> Option<(Span, DefId, bool)> {
    let lattrs = get_attrs(ctx.tcx(), def_id, &["creusot", "decl", "logic_alias"]);
    let pattrs = get_attrs(ctx.tcx(), def_id, &["creusot", "decl", "prophetic_alias"]);

    let (attr, is_prophetic) = match (lattrs.as_slice(), pattrs.as_slice()) {
        ([], []) => return None,

        ([a], []) => (a, false),
        ([], [a]) => (a, true),

        (_, []) | ([], _) => {
            let (name, attrs) =
                if lattrs.is_empty() { ("prophetic", &pattrs) } else { ("logic", &lattrs) };

            ctx.dcx().span_err(
                attrs.iter().map(|attr| attr.span).collect::<Vec<_>>(),
                format!("A function cannot have multiple {name} aliases"),
            );

            return None;
        }

        (_, _) => {
            ctx.dcx().span_err(
                lattrs.iter().chain(&pattrs).map(|attr| attr.span).collect::<Vec<_>>(),
                "Cannot use both `logic_alias` and `prophetic_alias` simultaneously",
            );

            return None;
        }
    };

    let symbol = match &attr.args {
        AttrArgs::Eq { expr, .. } => expr.symbol,
        _ => unreachable!(),
    };

    let ensures_def_id = ctx.creusot_item(symbol).unwrap();

    Some((attr.span, ensures_def_id, is_prophetic))
}

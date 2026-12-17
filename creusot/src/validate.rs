//! Creusot-specific validations

mod erasure;
mod ghost;
mod incorrect_attributes;
mod opacity;
mod purity;
mod recursive_types;
mod safety;
mod terminates;
mod tokens_new;
mod traits;

use std::ops::Deref as _;

pub(crate) use self::{
    erasure::{AnfBlock, a_normal_form_for_export, a_normal_form_without_specs},
    ghost::GhostValidate,
};
pub(self) use ghost::{get_ghost_begin_stmt, is_ghost_end_expr};

use self::{
    incorrect_attributes::validate_incorrect_attributes,
    opacity::validate_opacity,
    purity::validate_purity,
    terminates::validate_terminates,
    traits::{validate_impls, validate_traits},
};
use crate::{
    backend::is_trusted_item,
    contracts_items::{
        get_builtin, get_intrinsic, is_extern_spec, is_no_translate, is_spec,
        tool_attr_path_matches,
    },
    ctx::TranslationCtx,
    validate::{
        erasure::validate_erasures, recursive_types::validate_recursive_types,
        safety::validate_safety, tokens_new::validate_tokens_new,
    },
};
use rustc_hir::HirId;
use rustc_middle::ty::{Ty, TyCtxt, TyKind};
use rustc_span::Symbol;

pub fn is_ghost_block(tcx: TyCtxt, id: HirId) -> bool {
    let attrs = tcx.hir_attrs(id);
    attrs.iter().any(|a| tool_attr_path_matches(a, &["creusot", "ghost_block"]))
}

pub(crate) fn is_ghost_or_snap(tcx: TyCtxt, ty: Ty) -> bool {
    match ty.kind() {
        TyKind::Adt(containing_type, _) => {
            let intr = get_intrinsic(tcx, containing_type.did());
            intr == Some(Symbol::intern("ghost")) || intr == Some(Symbol::intern("snapshot"))
        }
        _ => false,
    }
}

pub(crate) fn validate(ctx: &TranslationCtx) {
    debug!("Validating...");
    for local_id in ctx.tcx.hir_body_owners() {
        let def_id = local_id.to_def_id();
        let (thir, expr) = ctx.thir_body(local_id);
        let thir = thir.borrow();
        let thir = (thir.deref(), expr);
        if get_builtin(ctx.tcx, def_id).is_some() || ctx.intrinsic(def_id).synthetic() {
            continue;
        }
        if is_extern_spec(ctx.tcx, def_id)
            || is_spec(ctx.tcx, def_id)
            || !is_no_translate(ctx.tcx, def_id)
        {
            validate_purity(ctx, def_id, thir);
            if !is_trusted_item(ctx.tcx, def_id) {
                validate_tokens_new(ctx, def_id, thir);
            }
            validate_incorrect_attributes(ctx.tcx, def_id);
            validate_opacity(ctx, def_id);
        }
    }
    validate_safety(ctx);
    validate_traits(ctx);
    validate_impls(ctx);
    validate_recursive_types(ctx);
    let variant_calls = validate_terminates(ctx);
    *ctx.variant_calls.borrow_mut() = variant_calls;
    validate_erasures(ctx);
}

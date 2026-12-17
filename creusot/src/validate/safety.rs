use crate::{
    backend::is_trusted_item,
    contracts_items::{Intrinsic, is_logic, is_no_translate},
    ctx::TranslationCtx,
    lints::{Diagnostics, UNCHECKED_UNSAFE},
    naming::name,
};
use rustc_errors::MultiSpan;
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::ty::TyCtxt;

pub fn validate_safety(ctx: &TranslationCtx) {
    for local_id in ctx.hir_body_owners() {
        let def_id = local_id.to_def_id();
        if is_no_translate(ctx.tcx, def_id)
            || is_logic(ctx.tcx, def_id)
            || is_trusted_item(ctx.tcx, def_id)
        {
            continue;
        }
        safety_check(ctx, def_id);
    }
}

/// If this function has safety obligations (a safe function containing unsafe blocks),
/// check that its preconditions are trivial in `nopanic` mode,
/// of the form `mode!().nopanic() ==> _`.
fn safety_check(ctx: &TranslationCtx, def_id: DefId) {
    if matches!(ctx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn)
        && is_safe(ctx.tcx, def_id)
        && has_nonghost_unsafe_block(ctx.tcx, def_id)
    {
        let sig = ctx.sig(def_id);
        for pre in &sig.contract.requires {
            use crate::translation::pearlite::{Literal::Bool, TermKind::*};
            if let Impl { lhs: ref arg, .. } = pre.term.kind
                && let Call { id, ref args, .. } = arg.kind
                && Intrinsic::ModeNoPanic.is(ctx, id)
                && let Var(v) = args[0].kind
                && v.0 == name::mode()
            {
                continue;
            }
            if let Lit(Bool(true)) = pre.term.kind {
                continue;
            }
            let mut spans = MultiSpan::from_span(ctx.def_span(def_id));
            spans.push_span_label(
                pre.term.span,
                "This condition is not guarded by `mode!().nopanic()`",
            );
            // Warn for now
            ctx.tcx.emit_node_span_lint(
                UNCHECKED_UNSAFE,
                rustc_hir::HirId::make_owner(def_id.expect_local()),
                spans,
                Diagnostics::UncheckedUnsafe,
            );
            break;
        }
    }
}

fn is_safe(tcx: TyCtxt, def_id: DefId) -> bool {
    tcx.fn_sig(def_id).skip_binder().skip_binder().safety().is_safe()
}

// Don't warn about unsafe blocks in ghost blocks.
fn has_nonghost_unsafe_block(tcx: TyCtxt, def_id: DefId) -> bool {
    use rustc_hir::{self as hir, intravisit::Visitor};
    use rustc_middle::hir::nested_filter::OnlyBodies;
    use std::ops::ControlFlow;
    struct HasUnsafeBlock<'tcx>(TyCtxt<'tcx>);
    impl<'tcx> Visitor<'tcx> for HasUnsafeBlock<'tcx> {
        type NestedFilter = OnlyBodies;
        type Result = ControlFlow<()>;

        fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
            self.0
        }

        fn visit_block(&mut self, b: &'tcx hir::Block<'tcx>) -> Self::Result {
            use rustc_hir::UnsafeSource::UserProvided;
            if let hir::BlockCheckMode::UnsafeBlock(UserProvided) = b.rules {
                return ControlFlow::Break(());
            }
            for (i, stmt) in b.stmts.iter().enumerate() {
                if let ControlFlow::Break(()) = self.visit_stmt(stmt) {
                    if i > 0 && super::get_ghost_begin_stmt(self.0, &b.stmts[i - 1]).is_some() {
                        continue;
                    } else {
                        return ControlFlow::Break(());
                    }
                }
            }
            if let Some(expr) = b.expr
                && let ControlFlow::Break(()) = self.visit_expr(expr)
                && !is_ghost_end_call(self.0, expr)
            {
                return ControlFlow::Break(());
            }
            ControlFlow::Continue(())
        }
    }
    HasUnsafeBlock(tcx).visit_body(tcx.hir_body_owned_by(def_id.expect_local())).is_break()
}

fn is_ghost_end_call(tcx: TyCtxt, e: &rustc_hir::Expr) -> bool {
    if let rustc_hir::ExprKind::Call(f, _) = e.kind {
        super::is_ghost_end_expr(tcx, f)
    } else {
        false
    }
}

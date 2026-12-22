use crate::{contracts_items::Intrinsic, ctx::TranslationCtx};
use rustc_hir::def_id::DefId;
use rustc_middle::{
    thir::{self, ExprId, ExprKind, Thir, visit::Visitor},
    ty::TyKind,
};
use rustc_span::Span;

pub(crate) fn validate_tokens_new<'tcx>(
    ctx: &TranslationCtx<'tcx>,
    def_id: DefId,
    (thir, expr): (&Thir<'tcx>, ExprId),
) {
    let mut in_main = false;
    if let Some((main_did, _)) = ctx.entry_fn(()) {
        in_main = def_id == main_did;
    }
    TokensNewVisitor { ctx, thir, in_main, in_loop: false, already_called: None }
        .visit_expr(&thir[expr]);
}

struct TokensNewVisitor<'a, 'tcx> {
    ctx: &'a TranslationCtx<'tcx>,
    thir: &'a Thir<'tcx>,
    in_main: bool,
    in_loop: bool,
    already_called: Option<Span>,
}

impl<'a, 'tcx> Visitor<'a, 'tcx> for TokensNewVisitor<'a, 'tcx> {
    fn thir(&self) -> &'a Thir<'tcx> {
        self.thir
    }

    fn visit_expr(&mut self, expr: &'a thir::Expr<'tcx>) {
        if let &TyKind::FnDef(func_did, _) = expr.ty.kind()
            && Intrinsic::TokensNew.is(self.ctx, func_did)
        {
            self.ctx.dcx().span_err(
                expr.span,
                format!(
                    "{} can only be called directly, not used as a value",
                    self.ctx.def_path_str(func_did)
                ),
            );
            return;
        }
        match expr.kind {
            ExprKind::Call { fun, .. }
                if let fun = &self.thir[fun]
                    && is_literal(&self.thir, fun)
                    && let &TyKind::FnDef(func_did, _) = fun.ty.kind()
                    && Intrinsic::TokensNew.is(self.ctx, func_did) =>
            {
                if !self.in_main {
                    self.ctx.dcx().span_err(
                        expr.span,
                        format!("{} can only be called in `main`", self.ctx.def_path_str(func_did)),
                    );
                } else if self.in_loop {
                    self.ctx.dcx().span_err(
                        expr.span,
                        format!("{} cannot be called in a loop", self.ctx.def_path_str(func_did)),
                    );
                } else if let Some(span) = self.already_called {
                    self.ctx
                        .dcx()
                        .struct_span_err(
                            expr.span,
                            format!("{} can only be called once", self.ctx.def_path_str(func_did)),
                        )
                        .with_span_note(span, "already called here")
                        .emit();
                } else {
                    self.already_called = Some(expr.span)
                }
                return;
            }
            ExprKind::Loop { .. } => {
                let in_loop = std::mem::replace(&mut self.in_loop, true);
                thir::visit::walk_expr(self, expr);
                self.in_loop = in_loop;
                return;
            }
            _ => {}
        }
        thir::visit::walk_expr(self, expr)
    }
}

fn is_literal<'a, 'tcx: 'a>(thir: &'a Thir<'tcx>, mut expr: &'a thir::Expr<'tcx>) -> bool {
    loop {
        match expr.kind {
            ExprKind::Scope { value, .. } => expr = &thir[value],
            ExprKind::ZstLiteral { .. } => return true,
            _ => return false,
        }
    }
}

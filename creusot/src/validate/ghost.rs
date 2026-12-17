//! Validate that `ghost!` does not modify program variables

use rustc_hir::{
    Block, Expr, ExprKind, HirId, LetStmt, PatKind, QPath, Stmt, StmtKind,
    def::{CtorKind, CtorOf, DefKind, Res},
    def_id::DefId,
    intravisit::{Visitor, walk_expr},
};
use rustc_hir_typeck::expr_use_visitor::{Delegate, ExprUseVisitor, PlaceBase, PlaceWithHirId};
use rustc_lint::{LateContext, LateLintPass, LintPass, LintVec};
use rustc_middle::ty::{BorrowKind, TyCtxt, UpvarId, UpvarPath};
use rustc_span::{Span, Symbol};
use std::collections::HashSet;

use crate::{
    contracts_items::{is_pearlite, tool_attr_path_matches},
    validate::{get_intrinsic, is_ghost_or_snap},
};

#[derive(Default)]
pub struct GhostValidate {
    ghost_blocks: HashSet<HirId>,
    /// Occurrences of `GhostBegin` and `ghost_end`
    ghost_delim: HashSet<HirId>,
}

impl LintPass for GhostValidate {
    fn name(&self) -> &'static str {
        ""
    }
    fn get_lints(&self) -> LintVec {
        Vec::new()
    }
}

impl<'tcx> LateLintPass<'tcx> for GhostValidate {
    fn check_block(&mut self, cx: &LateContext<'tcx>, block: &'tcx Block<'tcx>) {
        let tcx = cx.tcx;
        let mut ghost_exprs = vec![];
        self.ghost_blocks(cx, block, &mut ghost_exprs);
        if tcx.hir_parent_id_iter(block.hir_id).any(|id| self.ghost_blocks.contains(&id)) {
            // The parent `ghost` block will take care of doing the necessary checks.
            // As a bonus, this kind of code is now allowed:
            // ```
            // ghost! {
            //     let mut x = 1;
            //     ghost! {
            //         x = 2;
            //     };
            // }
            // ```
            return;
        }
        for expr in ghost_exprs {
            let mut control_flow = GhostControlFlow { loop_labels: Vec::new(), errors: Vec::new() };
            control_flow.visit_expr(expr);

            // Check that all captures are ghost/copy
            let mut places =
                GhostValidatePlaces { bound_variables: HashSet::new(), tcx, errors: Vec::new() };
            let Ok(()) = ExprUseVisitor::for_clippy(cx, expr.hir_id.owner.def_id, &mut places)
                .walk_expr(expr);

            for (span, msg) in control_flow.errors {
                tcx.dcx()
                    .struct_span_err(span, msg)
                    .with_note("control flow cannot escape the `ghost!` block")
                    .emit();
            }
            for &(id, base, written) in &places.errors {
                let mut err = tcx.dcx().struct_span_err(
                    tcx.hir_span(id),
                    if written {
                        "cannot write to a non-ghost variable in a `ghost!` block"
                    } else {
                        "cannot move a non-ghost variable into a `ghost!` block"
                    },
                );
                if let Some(base) = base {
                    err.span_note(
                        tcx.hir_span(base),
                        if written {
                            "variable defined here"
                        } else {
                            "variable defined here is not copy"
                        },
                    );
                }
                err.emit();
            }
        }
    }

    fn check_expr(&mut self, cx: &LateContext<'tcx>, expr: &'tcx Expr<'tcx>) {
        if let ExprKind::Path(_) = expr.kind
            && (is_ghost_begin_expr(cx.tcx, expr) || is_ghost_end_expr(cx.tcx, expr))
            && !self.ghost_delim.contains(&expr.hir_id)
        {
            cx.tcx.dcx().struct_span_err(expr.span, "ill-formed ghost block").emit();
        }
    }
}

impl GhostValidate {
    fn ghost_blocks<'tcx>(
        &mut self,
        cx: &LateContext<'tcx>,
        block: &Block<'tcx>,
        blocks: &mut Vec<&'tcx Expr<'tcx>>,
    ) {
        if block.stmts.len() == 1 {
            let Some(e1) = block.expr else {
                return;
            };
            let ExprKind::Call(f1, ref a1) = e1.kind else {
                return;
            };
            let Some(s0_id) = get_ghost_begin_stmt(cx.tcx, &block.stmts[0]) else {
                return;
            };
            if !is_ghost_end_expr(cx.tcx, &f1) {
                return;
            }
            assert! { a1.len() == 1 };
            self.ghost_delim.insert(s0_id);
            self.ghost_delim.insert(f1.hir_id);
            let e1 = &a1[0];
            self.ghost_blocks.insert(e1.hir_id);
            blocks.push(e1);
            return;
        }
        for (i, s0) in block.stmts.iter().enumerate() {
            let Some(s0_id) = get_ghost_begin_stmt(cx.tcx, s0) else {
                continue;
            };
            let Some(s1) = block.stmts.get(i + 1) else {
                continue;
            };
            let Some(s2) = block.stmts.get(i + 2) else {
                continue;
            };
            let StmtKind::Let(LetStmt { pat, init: Some(e1), els: None, .. }) = s1.kind else {
                continue;
            };
            let PatKind::Binding(_, pat_id, _, _) = pat.kind else {
                continue;
            };
            let StmtKind::Let(LetStmt { init: Some(e2), els: None, .. }) = s2.kind else {
                continue;
            };
            let ExprKind::Call(f2, ref a2) = e2.kind else {
                continue;
            };
            if !is_ghost_end_expr(cx.tcx, f2) {
                continue;
            }
            assert!(a2.len() == 1);
            if let ExprKind::Path(QPath::Resolved(_, p)) = a2[0].kind
                && let Res::Local(a) = p.res
                && a != pat_id
            {
                continue;
            }
            self.ghost_delim.insert(s0_id);
            self.ghost_delim.insert(f2.hir_id);
            self.ghost_blocks.insert(e1.hir_id);
            blocks.push(&e1);
        }
    }
}

fn is_ghost_begin(tcx: TyCtxt, id: DefId) -> bool {
    get_intrinsic(tcx, id) == Some(Symbol::intern("ghost_begin"))
}

fn is_ghost_begin_expr(tcx: TyCtxt, e: &Expr) -> bool {
    let ExprKind::Path(QPath::Resolved(_, path)) = e.kind else {
        return false;
    };
    let Res::Def(DefKind::Ctor(CtorOf::Struct, CtorKind::Const), id) = path.res else {
        return false;
    };
    is_ghost_begin(tcx, id)
}

pub(super) fn get_ghost_begin_stmt(tcx: TyCtxt, s: &Stmt) -> Option<HirId> {
    let (StmtKind::Expr(e0) | StmtKind::Semi(e0)) = s.kind else {
        return None;
    };
    if is_ghost_begin_expr(tcx, e0) { Some(e0.hir_id) } else { None }
}

fn is_ghost_end(tcx: TyCtxt, id: DefId) -> bool {
    get_intrinsic(tcx, id) == Some(Symbol::intern("ghost_end"))
}

pub(super) fn is_ghost_end_expr(tcx: TyCtxt, e: &Expr) -> bool {
    let ExprKind::Path(QPath::Resolved(_, p1)) = e.kind else {
        return false;
    };
    let Res::Def(_, id) = p1.res else {
        return false;
    };
    is_ghost_end(tcx, id)
}

/// Check that we do not escape the ghost block with e.g. `return`.
struct GhostControlFlow {
    loop_labels: Vec<Option<rustc_ast::Label>>,
    errors: Vec<(Span, &'static str)>,
}

impl<'tcx> Visitor<'tcx> for GhostControlFlow {
    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) -> Self::Result {
        match expr.kind {
            ExprKind::Break(dest, _) => {
                if !self.loop_labels.contains(&dest.label) {
                    self.errors.push((expr.span, "cannot `break` to an outer loop in ghost code"))
                }
            }
            ExprKind::Continue(dest) => {
                if !self.loop_labels.contains(&dest.label) {
                    self.errors
                        .push((expr.span, "cannot `continue` to an outer loop in ghost code"))
                }
            }
            ExprKind::Ret { .. } => {
                self.errors.push((expr.span, "cannot use `return` in ghost code"))
            }
            ExprKind::Become { .. } => {
                self.errors.push((expr.span, "cannot use `become` in ghost code"))
            }
            ExprKind::Yield { .. } => {
                self.errors.push((expr.span, "cannot use `yield` in ghost code"))
            }
            ExprKind::Loop(_, label, _, _) => {
                self.loop_labels.push(label);
                walk_expr(self, expr);
                self.loop_labels.pop();
                return;
            }
            _ => {}
        }
        walk_expr(self, expr)
    }
}

/// Check that we do not change program variables in the ghost block.
struct GhostValidatePlaces<'tcx> {
    bound_variables: HashSet<HirId>,
    tcx: TyCtxt<'tcx>,
    /// Contains the hir node of the written node, as well as the (eventual) node for
    /// the definition of the variable.
    ///
    /// The third field determines if the value was written to or moved (for diagnostics)
    errors: Vec<(HirId, Option<HirId>, bool)>,
}

impl<'tcx> GhostValidatePlaces<'tcx> {
    fn bound_in_block(&self, place_with_id: &PlaceWithHirId) -> bool {
        match place_with_id.place.base {
            PlaceBase::Rvalue => true,
            PlaceBase::Local(hir_id) => self.bound_variables.contains(&hir_id),
            PlaceBase::Upvar(upvar_id) => self.bound_variables.contains(&upvar_id.var_path.hir_id),
            _ => false,
        }
    }
}

fn base_hir_node(place: &PlaceWithHirId) -> Option<HirId> {
    match place.place.base {
        PlaceBase::Rvalue | PlaceBase::StaticItem => None,
        PlaceBase::Local(hir_id)
        | PlaceBase::Upvar(UpvarId { var_path: UpvarPath { hir_id }, closure_expr_id: _ }) => {
            Some(hir_id)
        }
    }
}

fn is_ghost_let(tcx: TyCtxt, id: HirId) -> bool {
    for id in tcx.hir_parent_id_iter(id) {
        let attrs = tcx.hir_attrs(id);
        if attrs.iter().any(|a| tool_attr_path_matches(a, &["creusot", "ghost_let"])) {
            return true;
        }
    }
    false
}

impl<'tcx> Delegate<'tcx> for GhostValidatePlaces<'tcx> {
    fn consume(&mut self, place_with_id: &PlaceWithHirId<'tcx>, diag_expr_id: HirId) {
        let ty = place_with_id.place.ty();
        let base_id = base_hir_node(place_with_id);
        // No need to check for copy types, they cannot appear here
        if self.bound_in_block(place_with_id)
            || is_ghost_or_snap(self.tcx, ty)
            || base_id.is_some_and(|id| is_ghost_let(self.tcx, id))
        {
            return;
        }

        let mut enclosing_def_ids = self.tcx.hir_parent_iter(place_with_id.hir_id);
        if enclosing_def_ids.any(|(_, node)| {
            node.associated_body()
                .is_some_and(|(def_id, _)| is_pearlite(self.tcx, def_id.to_def_id()))
        }) {
            // Moving into a pearlite closure is ok
            return;
        }
        self.errors.push((diag_expr_id, base_id, false));
    }

    fn use_cloned(&mut self, place_with_id: &PlaceWithHirId<'tcx>, diag_expr_id: HirId) {
        self.consume(place_with_id, diag_expr_id)
    }

    fn borrow(
        &mut self,
        place_with_id: &PlaceWithHirId<'tcx>,
        diag_expr_id: HirId,
        bk: BorrowKind,
    ) {
        let ty = place_with_id.place.ty();
        if self.bound_in_block(place_with_id)
            || is_ghost_or_snap(self.tcx, ty)
            || bk == BorrowKind::Immutable
        {
            return;
        }
        self.errors.push((diag_expr_id, base_hir_node(place_with_id), true));
    }

    fn mutate(&mut self, assignee_place: &PlaceWithHirId<'tcx>, diag_expr_id: HirId) {
        let ty = assignee_place.place.ty();
        if self.bound_in_block(assignee_place) || is_ghost_or_snap(self.tcx, ty) {
            return;
        }
        self.errors.push((diag_expr_id, base_hir_node(assignee_place), true));
    }

    fn fake_read(
        &mut self,
        _: &PlaceWithHirId<'tcx>,
        _: rustc_middle::mir::FakeReadCause,
        _: HirId,
    ) {
        // Fake reads are noops, so no need to do anything
    }

    fn copy(&mut self, _: &PlaceWithHirId<'tcx>, _: HirId) {
        // It is always ok to copy data inside a ghost block
    }

    fn bind(&mut self, binding_place: &PlaceWithHirId<'tcx>, _: HirId) {
        let var = match binding_place.place.base {
            PlaceBase::Local(hir_id) => hir_id,
            _ => unreachable!(),
        };
        self.bound_variables.insert(var);
    }
}

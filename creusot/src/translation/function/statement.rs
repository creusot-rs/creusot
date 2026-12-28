use super::{BodyTranslator, TranslationError};
use crate::{
    contracts_items::{
        is_assertion, is_before_loop, is_erasure, is_invariant, is_snapshot_closure, is_spec,
        is_variant,
    },
    ctx::HasTyCtxt as _,
    translation::{
        fmir::{self, LocalDecl, LocalKind, Operand, RValue},
        pearlite::{Ident, Term},
    },
    util::maybe_uninit_contents,
};
use rustc_ast::Mutability;
use rustc_hir::def_id::DefId;
use rustc_middle::{
    mir::{
        BorrowKind::*, CastKind, Location, Operand::*, Place, Rvalue, SourceInfo, Statement,
        StatementKind,
    },
    ty::{self, ConstKind, Ty, TyCtxt, TyKind, UintTy, adjustment::PointerCoercion},
};
use rustc_span::{Span, sym};

impl<'tcx> BodyTranslator<'_, 'tcx> {
    pub(super) fn translate_statement(&mut self, statement: &'_ Statement<'tcx>, loc: Location) {
        let si = statement.source_info;
        self.resolve_at(loc, si.span);
        self.activate_two_phases(loc, si.span);
        match statement.kind {
            StatementKind::Assign((pl, ref rv)) => {
                self.translate_assign(si, pl, rv, loc);
            }

            // All these instructions are no-ops in the dynamic semantics, but may trigger resolution
            StatementKind::Nop
            | StatementKind::StorageDead(_)
            | StatementKind::StorageLive(_)
            | StatementKind::FakeRead(_)
            | StatementKind::AscribeUserType(_, _)
            | StatementKind::Coverage(_)
            | StatementKind::PlaceMention(_)
            | StatementKind::ConstEvalCounter
            | StatementKind::BackwardIncompatibleDropHint { .. } => {}
            StatementKind::SetDiscriminant { .. } => {
                self.crash_and_error(statement.source_info.span, "SetDiscriminant is not supported")
            }
            StatementKind::Intrinsic(_) => {
                self.crash_and_error(statement.source_info.span, "intrinsics are not supported")
            }
        }
    }

    fn translate_assign(
        &mut self,
        si: SourceInfo,
        place: Place<'tcx>,
        rvalue: &'_ Rvalue<'tcx>,
        loc: Location,
    ) {
        let ty = rvalue.ty(self.body, self.tcx());
        let span = si.span;
        let rval: RValue<'tcx> = match rvalue {
            Rvalue::Use(op, _) => match op {
                Move(_pl) | Copy(_pl) => RValue::Operand(self.translate_operand(op, span)),
                Constant(c) => {
                    if let TyKind::Closure(def_id, _) = c.const_.ty().peel_refs().kind()
                        && is_snapshot_closure(self.tcx(), *def_id)
                    {
                        return;
                    };
                    RValue::Operand(self.translate_operand(op, span))
                }
                RuntimeChecks(_) => self.ctx.crash_and_error(
                    si.span,
                    format!("MIR code used an unsupported Rvalue {rvalue:?}"),
                ),
            },
            &Rvalue::Ref(_, ss, pl) => match ss {
                Fake(..) => return,
                Shared => {
                    if self.erased_locals.contains(pl.local) {
                        return;
                    }
                    RValue::Operand(Operand::ShrBorrow(Box::new(Operand::Place(
                        self.translate_place(pl, span),
                    ))))
                }
                // Special case to support const-promoted `&mut []`
                Mut { .. } if self.borrow_data.is_none() && is_mut_ref_empty(&ty) => {
                    self.emit_mut_borrow(place, pl, fmir::BorrowKind::Mut, span);
                    // No need to resolve: the length of the final value is set to 0 by the type invariant
                    return;
                }
                Mut { .. } => {
                    let Some(borrow_data) = &self.borrow_data else { self.error_no_borrow_data() };
                    if self.erased_locals.contains(pl.local) || borrow_data.is_two_phases_at(loc) {
                        return;
                    }
                    let is_final = borrow_data.is_final_at(loc);
                    self.emit_mut_borrow(place, pl, is_final, span);
                    return;
                }
            },
            Rvalue::Discriminant(place) => RValue::Discriminant(self.translate_place(*place, span)),
            Rvalue::BinaryOp(op, (l, r)) => {
                if l.ty(self.body, self.tcx()).is_fn_ptr() {
                    // rustc may merge functions with the same code, so pointers to functions with
                    // different contracts can be equal.
                    self.ctx.error(span, "comparing function pointers is not supported").emit();
                    return;
                }
                RValue::BinOp(*op, self.translate_operand(l, span), self.translate_operand(r, span))
            }
            Rvalue::UnaryOp(op, v) => RValue::UnaryOp(*op, self.translate_operand(v, span)),
            Rvalue::Aggregate(kind, ops) => {
                use rustc_middle::mir::AggregateKind::*;
                let fields = ops.iter().map(|op| self.translate_operand(op, span)).collect();

                match kind {
                    Tuple => RValue::Tuple(fields),
                    Adt(adt, varix, subst, _, _) => {
                        let adt_def = self.ctx.adt_def(*adt);
                        if adt_def.is_union() {
                            TranslationError::UnionConstruction.crash(self.ctx, span);
                        }
                        RValue::Constructor(adt_def.variant(*varix).def_id, *subst, fields)
                    }
                    Closure(def_id, subst) => {
                        if is_variant(self.tcx(), *def_id) || is_before_loop(self.tcx(), *def_id) {
                            return;
                        } else if is_invariant(self.tcx(), *def_id) {
                            match self.invariant_assertions.remove(def_id) {
                                None => return,
                                Some((cond, msg)) => {
                                    self.emit_statement(fmir::Statement {
                                        kind: fmir::StatementKind::Assertion {
                                            cond,
                                            msg: Some(msg),
                                            check: true,
                                            assume: true,
                                        },
                                        span,
                                    });
                                    return;
                                }
                            }
                        } else if is_assertion(self.tcx(), *def_id) {
                            let assertion = self
                                .assertions
                                .remove(def_id)
                                .expect("Could not find body of assertion");
                            self.emit_statement(fmir::Statement {
                                kind: fmir::StatementKind::Assertion {
                                    cond: assertion.term,
                                    msg: Some("expl:assertion".to_owned()),
                                    check: !assertion.is_trusted,
                                    assume: true,
                                },
                                span,
                            });
                            return;
                        } else if is_spec(self.tcx(), *def_id) || is_erasure(self.tcx(), *def_id) {
                            return;
                        } else {
                            RValue::Constructor(*def_id, *subst, fields)
                        }
                    }
                    Array(_) => RValue::Array(fields),
                    _ => self.crash_and_error(
                        si.span,
                        format!("the rvalue {:?} is not currently supported", kind),
                    ),
                }
            }
            Rvalue::Cast(
                CastKind::IntToInt
                | CastKind::PtrToPtr
                | CastKind::IntToFloat
                | CastKind::FloatToInt
                | CastKind::FloatToFloat,
                op,
                cast_ty,
            ) => {
                let op_ty = op.ty(self.body, self.tcx());
                RValue::Cast(self.translate_operand(op, span), op_ty, *cast_ty)
            }
            Rvalue::Repeat(op, len) => RValue::Repeat(
                self.translate_operand(op, span),
                Operand::term(Term::const_(*len, Ty::new_uint(self.tcx(), UintTy::Usize), si.span)),
            ),
            Rvalue::Cast(CastKind::PointerCoercion(PointerCoercion::Unsize, _), op, ty) => {
                let Some(t) = ty.builtin_deref(true) else {
                    self.crash_and_error(
                        si.span,
                        format!("unsupported cast from {} to {}", op.ty(self.body, self.tcx()), ty),
                    )
                };
                if t.is_slice() && !ty.is_raw_ptr() {
                    // treat &[T; N] to &[T] casts as normal assignments
                    RValue::Operand(self.translate_operand(op, span))
                } else {
                    RValue::Cast(
                        self.translate_operand(op, span),
                        op.ty(self.body, self.tcx()),
                        *ty,
                    )
                }
            }
            &Rvalue::RawPtr(_, pl) => RValue::Ptr(self.translate_place(pl, span)),
            Rvalue::Cast(
                CastKind::PointerCoercion(PointerCoercion::MutToConstPointer, _),
                op,
                _,
            ) => RValue::Operand(self.translate_operand(op, span)),
            Rvalue::Cast(
                CastKind::PointerCoercion(
                    PointerCoercion::ReifyFnPointer(_) | PointerCoercion::ClosureFnPointer(_),
                    _,
                ),
                op,
                ty,
            ) if ty.fn_sig(self.tcx()).skip_binder().is_fn_trait_compatible() => {
                RValue::Cast(self.translate_operand(op, span), op.ty(self.body, self.tcx()), *ty)
            }
            Rvalue::Cast(
                CastKind::PointerCoercion(..)
                | CastKind::PointerExposeProvenance
                | CastKind::PointerWithExposedProvenance
                | CastKind::FnPtrToPtr
                | CastKind::Subtype
                | CastKind::Transmute
                | CastKind::BoxDerefTransmute,
                _,
                _,
            ) => self.ctx.crash_and_error(si.span, format!("Unsupported pointer cast: {rvalue:?}")),
            Rvalue::CopyForDeref(_)
            | Rvalue::Reborrow(..)
            | Rvalue::ThreadLocalRef(_)
            | Rvalue::WrapUnsafeBinder(_, _) => self.ctx.crash_and_error(
                si.span,
                format!("MIR code used an unsupported Rvalue {rvalue:?}"),
            ),
        };

        if let Some((dest, contents_ty)) = maybe_uninit_contents(self.tcx(), self.body, place) {
            self.emit_maybe_uninit_init(dest, contents_ty, rval, span);
        } else if !ty.is_unit() {
            self.emit_assignment(place, rval, span);
        }
    }

    /// Emit the in-place initialization of `dest: MaybeUninit<ty>` with `rval`, as if it were
    /// `dest = MaybeUninit::new(rval)`. In particular, this checks the type invariant of `rval`,
    /// which cannot be checked later because `MaybeUninit` has a trivial invariant.
    fn emit_maybe_uninit_init(
        &mut self,
        dest: Place<'tcx>,
        ty: Ty<'tcx>,
        rval: RValue<'tcx>,
        span: Span,
    ) {
        let ty = self.ctx.erase_and_anonymize_regions(ty);
        let contents = Ident::fresh(self.ctx.crate_name(), "_contents");
        self.vars.insert(contents, LocalDecl { span, ty, kind: LocalKind::Temp });
        let contents = fmir::Place { local: contents, projection: Box::new([]) };
        self.emit_statement(fmir::Statement {
            kind: fmir::StatementKind::Assignment(contents.clone(), rval),
            span,
        });
        self.emit_statement(fmir::Statement {
            kind: fmir::StatementKind::Call(
                self.translate_place(dest, span),
                maybe_uninit_new(self.tcx()),
                self.ctx.mk_args(&[ty.into()]),
                Box::new([Operand::Place(contents)]),
                span,
            ),
            span: span.source_callsite(),
        });
    }

    pub(super) fn activate_two_phases(&mut self, loc: Location, span: Span) {
        let Some(borrow_data) = &mut self.borrow_data else {
            return;
        };
        for (lhs, rhs, is_final) in borrow_data.remove_two_phases_activated_at(loc) {
            self.emit_mut_borrow(lhs, rhs, is_final, span)
        }
    }

    /// Fail if mutable borrows are used and no borrow data is available.
    fn error_no_borrow_data(&self) -> ! {
        self.crash_and_error(
            self.body.span,
            format!(
                "can't translate {}: no data to resolve mutable borrows",
                self.tcx().def_path_str(self.body_id.def_id)
            ),
        );
    }
}

/// The `DefId` of `MaybeUninit::new`. We look it up by name, because it is neither a lang item nor
/// a diagnostic item.
fn maybe_uninit_new(tcx: TyCtxt) -> DefId {
    let maybe_uninit = tcx.lang_items().maybe_uninit().unwrap();
    tcx.inherent_impls(maybe_uninit)
        .iter()
        .flat_map(|&impl_id| tcx.associated_items(impl_id).filter_by_name_unhygienic(sym::new))
        .next()
        .expect("could not find `MaybeUninit::new`")
        .def_id
}

/// Check whether `ty` is of the form `&mut [T; 0]`
fn is_mut_ref_empty<'tcx>(ty: &Ty<'tcx>) -> bool {
    let TyKind::Ref(_, ty, Mutability::Mut) = ty.kind() else {
        return false;
    };
    let TyKind::Array(_, len) = ty.kind() else {
        return false;
    };
    let ConstKind::Value(value) = len.kind() else {
        return false;
    };
    let ty::ValTreeKind::Leaf(scalar) = *value.valtree else {
        return false;
    };
    scalar.is_null()
}

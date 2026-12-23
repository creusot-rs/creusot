use crate::{
    contracts_items::get_builtin,
    ctx::{HasTyCtxt as _, TranslationCtx},
    logic_alias::subst_call as subst_alias,
    resolution::TraitResolved,
    translation::pearlite::{
        BinOp, Term, TermKind, UnOp,
        visit::{TermVisitorMut, super_visit_mut_term},
    },
};
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{
    GenericArgs, TypingEnv, Unnormalized, normalize_erasing_regions::NormalizationError,
};
use rustc_span::{DUMMY_SP, Span};

#[derive(Debug)]
pub(crate) enum NormalizeError<'tcx> {
    /// A trait item could not be resolved to an instance.
    Unresolved {
        span: Span,
        msg: String,
    },
    Normalize(NormalizationError<'tcx>),
}

impl<'tcx> NormalizeError<'tcx> {
    pub(crate) fn report(self, ctx: &TranslationCtx<'tcx>) -> ! {
        use NormalizeError::*;
        match self {
            Unresolved { span, msg } => ctx.crash_and_error(span, msg),
            Normalize(err) => {
                ctx.crash_and_error(DUMMY_SP, format!("failed to normalize term: {err:?}"))
            }
        }
    }
}

/// Resolve trait method calls, inline logic aliases and normalize types in `term`.
///
/// Rigid aliases in `term` are kept rigid: if `term` comes from a different
/// `TypingEnv` (or was not obtained from `EarlyBinder::instantiate`), the caller should
/// make it non-rigid with `ty::set_aliases_to_non_rigid` first.
pub(crate) fn try_normalize<'tcx>(
    ctx: &TranslationCtx<'tcx>,
    typing_env: TypingEnv<'tcx>,
    term: Unnormalized<'tcx, Term<'tcx>>,
) -> Result<Term<'tcx>, NormalizeError<'tcx>> {
    let mut term = term.skip_normalization();
    NormalizeTerm { typing_env, ctx }.visit_mut_term(&mut term)?;
    // The visitor only introduces terms that are already normalized in `typing_env`
    // (resolved instances, normalized logic aliases), so the rigid markers stay valid.
    ctx.try_normalize_erasing_regions(typing_env, Unnormalized::new(term))
        .map_err(NormalizeError::Normalize)
}

pub(crate) fn normalize<'tcx>(
    ctx: &TranslationCtx<'tcx>,
    typing_env: TypingEnv<'tcx>,
    term: Unnormalized<'tcx, Term<'tcx>>,
) -> Term<'tcx> {
    try_normalize(ctx, typing_env, term).unwrap_or_else(|err| err.report(ctx))
}

struct NormalizeTerm<'a, 'tcx> {
    typing_env: TypingEnv<'tcx>,
    ctx: &'a TranslationCtx<'tcx>,
}

impl<'a, 'tcx> TermVisitorMut<'tcx> for NormalizeTerm<'a, 'tcx> {
    type Error = NormalizeError<'tcx>;

    fn visit_mut_term(&mut self, term: &mut Term<'tcx>) -> Result<(), NormalizeError<'tcx>> {
        super_visit_mut_term(term, self)?;
        if let TermKind::Call { id, subst, args } = &mut term.kind {
            let Some(resolved) =
                TraitResolved::resolve_item(self.ctx.tcx, self.typing_env, *id, *subst)
                    .to_opt(*id, *subst)
            else {
                return Err(NormalizeError::Unresolved {
                    span: term.span,
                    msg: format!(
                        "could not resolve trait instance for {}{}",
                        self.ctx.def_path_str(*id),
                        subst.print_as_list()
                    ),
                });
            };

            (*id, *subst) = resolved;

            if let Some(mut new_term) =
                subst_alias(self.ctx, self.typing_env, *id, *subst, args.clone())
            {
                self.visit_mut_term(&mut new_term)?;
                *term = new_term;
            } else {
                term.kind =
                    optimize_builtin(self.ctx, *id, *subst, std::mem::replace(args, Box::new([])));
            }
        }
        Ok(())
    }
}

fn optimize_builtin<'tcx>(
    ctx: &TranslationCtx<'tcx>,
    id: DefId,
    subst: GenericArgs<'tcx>,
    args: Box<[Term<'tcx>]>,
) -> TermKind<'tcx> {
    use BinOp::*;
    use TermKind::*;
    use UnOp::*;

    if let Some(builtin_str) = get_builtin(ctx.tcx, id).as_ref().map(|s| s.as_str()) {
        if let Some(op) = match builtin_str {
            "int.Int.(+)" => Some(Add),
            "int.Int.(-)" => Some(Sub),
            "int.Int.(*)" => Some(Mul),
            "int.Int.(<=)" => Some(Le),
            "int.Int.(<)" => Some(Lt),
            "int.Int.(>=)" => Some(Ge),
            "int.Int.(>)" => Some(Gt),
            _ => None,
        } {
            let [lhs, rhs] = args.into_array().unwrap().map(Box::new);
            return Binary { op, lhs, rhs };
        }

        match builtin_str {
            "fin" => {
                let [term] = args.into_array().unwrap().map(Box::new);
                return Fin { term };
            }
            "identity" => {
                let [arg] = args.into_array().unwrap().map(Box::new);
                return Coerce { arg };
            }
            "int.Int.(-_)" => {
                let [arg] = args.into_array().unwrap().map(Box::new);
                return Unary { op: Neg, arg };
            }
            "bool.Bool.notb" => {
                let [arg] = args.into_array().unwrap().map(Box::new);
                return Unary { op: Not, arg };
            }
            _ => (),
        }
    }

    return Call { id, subst, args };
}

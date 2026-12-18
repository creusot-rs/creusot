use crate::{
    backend::closures::ClosSubst,
    contracts_items::{
        Intrinsic, creusot_clause_attrs, get_builtin, has_logic_alias, is_check_ghost,
        is_check_terminates, is_logic, is_trusted_ghost, is_trusted_terminates, is_unspecified,
    },
    ctx::*,
    lints::{Diagnostics, RESULT_PARAM},
    naming::{lowercase_prefix, name},
    translation::{
        external::ExternSpec,
        pearlite::{
            Ident, InProgram, NormalizeError, PIdent, Subst, Substable, Term, TermKind, TermSort,
            TermWithTriggers, Trigger, try_normalize,
        },
    },
    util::erased_identity_for_item,
};
use rustc_attr_ir::AttrArgs;
use rustc_hir::{HirId, Safety, def::DefKind, def_id::DefId};
use rustc_macros::{TyDecodable, TyEncodable, TypeFoldable, TypeVisitable};
use rustc_middle::ty::{
    EarlyBinder, GenericArg, GenericArgs, Ty, TyCtxt, TyKind, TypingEnv, Unnormalized,
};
use rustc_span::{DUMMY_SP, Span};
use rustc_type_ir::{ClosureKind, inherent::Ty as _};
use std::{assert_matches, collections::HashMap, iter::repeat};

#[derive(
    Eq,
    PartialEq,
    Ord,
    PartialOrd,
    Clone,
    Copy,
    Debug,
    TypeFoldable,
    TypeVisitable,
    TyEncodable,
    TyDecodable,
)]
pub enum ProgramPurity {
    /// Default purity
    Impure,
    /// Terminates (but might panic, e.g., `Vec` overflow)
    Terminates,
    /// Callable in ghost context (must terminate successfully)
    Ghost,
}

impl ProgramPurity {
    pub fn is_ghost(self) -> bool {
        self >= ProgramPurity::Ghost
    }

    pub fn is_terminates(self) -> bool {
        self >= ProgramPurity::Terminates
    }
}

impl std::fmt::Display for ProgramPurity {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        use ProgramPurity::*;
        match self {
            Impure => write!(f, "impure"),
            Terminates => write!(f, "terminates"),
            Ghost => write!(f, "ghost"),
        }
    }
}

/// A term with an "expl:" label (includes the "expl:" prefix)
#[derive(Clone, Debug, TypeFoldable, TypeVisitable, TyEncodable, TyDecodable)]
pub struct Condition<'tcx> {
    pub(crate) term: Term<'tcx>,
    /// Label including the "expl:" prefix.
    #[type_visitable(ignore)]
    #[type_foldable(identity)]
    pub(crate) expl: String,
}

#[derive(Debug, Clone, Copy, TypeVisitable, TypeFoldable, TyDecodable, TyEncodable)]
pub enum ContractSource {
    Basic { has_user_contract: bool },
    Inherited,
    ConstParam,
    Ctor,
    Extern,
    InheritedExtern,
    Unspecified,
}

#[derive(Clone, Debug, TypeFoldable, TypeVisitable, TyEncodable, TyDecodable)]
pub struct PreContract<'tcx> {
    pub(crate) indirect_trig: Box<[Trigger<'tcx>]>,
    pub(crate) variant: Option<Term<'tcx>>,
    pub(crate) requires: Vec<Condition<'tcx>>,
    pub(crate) ensures: Vec<(Box<[Trigger<'tcx>]>, Condition<'tcx>)>,
    pub(crate) alias: Option<(Span, Term<'tcx>, bool)>,
    pub(crate) alias_id: Option<DefId>,
    /// Ignored for logic functions
    pub(crate) purity: ProgramPurity,
    source: ContractSource,
}

impl<'tcx> PreContract<'tcx> {
    pub fn new(purity: ProgramPurity, source: ContractSource) -> Self {
        PreContract {
            indirect_trig: Box::new([]),
            variant: None,
            requires: Vec::new(),
            ensures: Vec::new(),
            alias: None,
            alias_id: None,
            purity,
            source,
        }
    }

    pub(crate) fn try_normalize(
        mut self,
        ctx: &TranslationCtx<'tcx>,
        typing_env: TypingEnv<'tcx>,
    ) -> Result<Self, NormalizeError<'tcx>> {
        for term in self
            .requires
            .iter_mut()
            .map(|cond| &mut cond.term)
            .chain(self.ensures.iter_mut().flat_map(|(triggers, cond)| {
                std::iter::once(&mut cond.term).chain(triggers.iter_mut().flat_map(|t| &mut t.0))
            }))
            .chain(self.variant.iter_mut())
        {
            *term = try_normalize(
                ctx,
                typing_env,
                std::mem::replace(term, /*Dummy*/ Term::true_(ctx.tcx)),
            )?;
        }
        Ok(self)
    }

    pub(crate) fn normalize(self, ctx: &TranslationCtx<'tcx>, typing_env: TypingEnv<'tcx>) -> Self {
        self.try_normalize(ctx, typing_env).unwrap_or_else(|err| err.report(ctx))
    }

    pub(crate) fn is_requires_false(&self) -> bool {
        self.requires.iter().any(|req| req.term.is_false())
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.requires.is_empty() && self.ensures.is_empty() && self.variant.is_none()
    }

    pub(crate) fn ensures_conj(&self, tcx: TyCtxt<'tcx>) -> Term<'tcx> {
        self.ensures.iter().fold(Term::true_(tcx), |postcond, (_, cond)| {
            Term::conj(postcond, cond.term.clone().spanned_nontrivial())
        })
    }

    pub(crate) fn requires_conj(&self, tcx: TyCtxt<'tcx>) -> Term<'tcx> {
        self.requires.iter().fold(Term::true_(tcx), |precond, cond| {
            Term::conj(precond, cond.term.clone().spanned_nontrivial())
        })
    }

    pub(crate) fn requires(&self) -> Vec<Term<'tcx>> {
        self.requires.iter().map(|cond| cond.term.clone().spanned_nontrivial()).collect()
    }

    pub(crate) fn check_ensures_no_trigger(&self, ctx: &TranslationCtx<'tcx>) {
        for (triggers, _) in &self.ensures {
            if let Some(t) = triggers.first() {
                ctx.error(
                    t.0[0].span,
                    "Triggers in ensures clauses are limited to logic functions.",
                )
                .emit();
            }
        }
    }

    /// The item has a contract written by the user, either on the item itself or inherited from
    /// the corresponding trait item.
    pub fn has_user_contract(&self) -> bool {
        matches!(
            self.source,
            ContractSource::Basic { has_user_contract: true } | ContractSource::Inherited
        )
    }

    pub fn inherited(&self) -> bool {
        matches!(self.source, ContractSource::Inherited)
    }

    pub fn unspecified(&self) -> bool {
        matches!(self.source, ContractSource::Unspecified)
    }

    pub fn const_param(&self) -> bool {
        matches!(self.source, ContractSource::ConstParam)
    }

    pub fn get_alias_info(&self) -> Option<(Span, DefId, bool)> {
        self.alias.as_ref().map(|alias| (alias.0, self.alias_id.unwrap(), alias.2))
    }
}

impl<'tcx> Substable<'tcx> for PreContract<'tcx> {
    fn subst_mut(&mut self, s: &impl Subst<'tcx>) {
        self.variant.subst_mut(s);
        self.requires.subst_mut(s);
        self.ensures.subst_mut(s);
    }
}

impl<'tcx> Substable<'tcx> for Condition<'tcx> {
    fn subst_mut(&mut self, s: &impl Subst<'tcx>) {
        self.term.subst_mut(s);
    }
}

/// [ContractClauses] is the most "raw" form of contract we have in Creusot,
/// in this stage, we have only gathered the [DefId]s of the items that hold the various contract
/// expressions.
#[derive(Clone, Debug)]
pub struct ContractClauses {
    indirect_trig: Option<DefId>,
    variant: Option<DefId>,
    requires: Vec<DefId>,
    ensures: Vec<DefId>,
    alias: Option<(Span, DefId, bool)>,
    pub(crate) purity: ProgramPurity,
}

impl ContractClauses {
    pub(crate) fn get_pre<'tcx>(
        self,
        ctx: &TranslationCtx<'tcx>,
        fn_name: &str,
        inputs: &[(PIdent, Span, Ty<'tcx>)],
        in_program: bool,
    ) -> EarlyBinder<'tcx, PreContract<'tcx>> {
        let has_user_contract =
            !self.requires.is_empty() || !self.ensures.is_empty() || self.variant.is_some();
        let source = ContractSource::Basic { has_user_contract };
        let sort = TermSort::Contract(inputs);
        use ProgramPurity::*;
        let mut requires = match self.purity {
            _ if !in_program => vec![],
            Impure => vec![Condition {
                term: Term::call_why(
                    why3::QName { module: ["Mode".into()].into(), name: "check_default".into() },
                    [Term::var(name::mode(), ctx.mode_ty())],
                    Ty::new_bool(ctx.tcx),
                )
                .not(),
                expl: format!("expl:{fn_name} program mode"),
            }],
            Terminates => vec![Condition {
                term: Term::call_why(
                    why3::QName { module: ["Mode".into()].into(), name: "check_terminates".into() },
                    [Term::var(name::mode(), ctx.mode_ty())],
                    Ty::new_bool(ctx.tcx),
                )
                .not(),
                expl: format!("expl: {fn_name} terminates mode"),
            }],
            Ghost => vec![],
        };
        let in_program =
            if in_program { InProgram::Yes { in_ghost: false } } else { InProgram::No };
        let n_requires = self.requires.len();
        let mut alias = None;
        requires.extend(self.requires.into_iter().enumerate().map(|(i, req_id)| {
            log::trace!("require clause {:?}", req_id);
            let mut expl = format!("expl:{fn_name} requires");
            if n_requires > 1 {
                expl.push_str(&format!(" #{i}"))
            }
            let term = *ctx.term(req_id, sort, in_program).no_triggers();
            Condition { term, expl }
        }));
        let n_ensures = self.ensures.len();
        let ensures = self
            .ensures
            .into_iter()
            .enumerate()
            .map(|(i, ens_id)| {
                log::trace!("ensures clause {:?}", ens_id);
                let mut expl = format!("expl:{fn_name} ensures");
                if n_ensures > 1 {
                    expl.push_str(&format!(" #{i}"))
                }

                let TermWithTriggers { term: deref!(term), triggers } =
                    ctx.term(ens_id, sort, in_program);

                if let Some((aspan, aid, proph)) = self.alias
                    && aid == ens_id
                {
                    if let TermKind::Binary { rhs, .. } = &term.kind {
                        alias = Some((aspan, *rhs.clone(), proph));
                    } else {
                        unreachable!("This should be an equality");
                    }
                }

                (triggers, Condition { term, expl })
            })
            .collect();
        let variant = self.variant.map(|var_id| {
            log::trace!("variant clause {:?}", var_id);
            *ctx.term(var_id, sort, in_program).no_triggers()
        });
        let indirect_trig = self
            .indirect_trig
            .map(|var_id| {
                log::trace!("indirect trigger clause {:?}", var_id);
                let TermWithTriggers { triggers, .. } = ctx.term(var_id, sort, in_program);
                triggers
            })
            .unwrap_or(Box::new([]));
        let alias_id = self.alias.map(|(_, id, _)| id);
        log::trace!("purity: {}", self.purity);
        EarlyBinder::bind(
            ctx.tcx,
            PreContract {
                variant,
                requires,
                ensures,
                alias,
                alias_id,
                purity: self.purity,
                source,
                indirect_trig,
            },
        )
    }
}

#[derive(Debug)]
#[allow(dead_code)]
pub enum SpecAttrError {
    InvalidTokens { id: DefId },
    InvalidTerm { id: DefId },
    MultipleVariant { id: DefId },
}

pub(crate) fn contract_clauses_of(
    ctx: &TranslationCtx,
    def_id: DefId,
) -> Result<ContractClauses, SpecAttrError> {
    use SpecAttrError::*;
    let get_creusot_item = |arg: &AttrArgs| {
        let predicate_name = match arg {
            AttrArgs::Eq { expr: l, .. } => l.symbol,
            _ => return Err(InvalidTokens { id: def_id }),
        };
        ctx.creusot_item(predicate_name).ok_or(InvalidTerm { id: def_id })
    };

    let requires = creusot_clause_attrs(ctx.tcx, def_id, "requires")
        .map(get_creusot_item)
        .collect::<Result<Vec<_>, _>>()?;
    let ensures = creusot_clause_attrs(ctx.tcx, def_id, "ensures")
        .map(get_creusot_item)
        .collect::<Result<Vec<_>, _>>()?;
    let alias = has_logic_alias(ctx, def_id);

    if alias.is_none()
        && let Some(trait_id) = ctx.tcx.trait_item_of(def_id)
        && let Some(alias) = has_logic_alias(ctx, trait_id)
    {
        let sp =
            alias.0.find_ancestor_not_from_macro().unwrap_or(alias.0).to(ctx.def_span(trait_id));
        let sid = ctx.def_span(def_id);
        let mut err =
            ctx.dcx().struct_span_err(sid, "Implicit logic alias in trait impl is not supported");
        err.span_note(sp, "Trait item has a `#[logic_alias]` attribute");
        err.span_suggestion_hidden(
            sid,
            "Trait item and Impl item must have the same `#[logic_alias]` attribute",
            "",
            rustc_errors::Applicability::MachineApplicable,
        );
        err.emit();
    }

    let mut it_variant = creusot_clause_attrs(ctx.tcx, def_id, "variant").map(get_creusot_item);
    let variant = it_variant.next().transpose()?;
    if it_variant.next().transpose()?.is_some() {
        return Err(MultipleVariant { id: def_id });
    }
    let purity = if is_check_ghost(ctx.tcx, def_id) || is_trusted_ghost(ctx.tcx, def_id) {
        ProgramPurity::Ghost
    } else if is_check_terminates(ctx.tcx, def_id) || is_trusted_terminates(ctx.tcx, def_id) {
        ProgramPurity::Terminates
    } else {
        ProgramPurity::Impure
    };

    let indirect_trig = creusot_clause_attrs(ctx.tcx, def_id, "indirect")
        .map(get_creusot_item)
        .next()
        .transpose()?;
    Ok(ContractClauses { requires, ensures, variant, purity, alias, indirect_trig })
}

pub(crate) fn inherited_extern_spec<'tcx, 'a>(
    ctx: &'a TranslationCtx<'tcx>,
    def_id: DefId,
) -> Option<(&'a ExternSpec<'tcx>, GenericArgs<'tcx>)> {
    if !ctx.non_creusot_crate(def_id.krate) {
        return None;
    }

    let assoc = ctx.opt_associated_item(def_id)?;
    let spec = ctx.extern_spec(assoc.trait_item_def_id()?)?;

    let impl_id = assoc.impl_container(ctx.tcx)?;
    let trait_ref = ctx
        .impl_opt_trait_ref(impl_id)?
        .instantiate(ctx.tcx, erased_identity_for_item(ctx.tcx, impl_id))
        .skip_normalization();
    let subst =
        erased_identity_for_item(ctx.tcx, def_id).rebase_onto(ctx.tcx, impl_id, trait_ref.args);

    Some((spec, subst))
}

/// Whether `def_id` inherits the contract of the trait item it implements (see `inherited_spec`).
///
/// Unlike `inherited_spec`, this only looks at attributes, so it can be called before the
/// translation context exists (e.g., during the liveness check). Contracts inherited from extern
/// specs (`inherited_extern_spec`) are not taken into account.
pub(crate) fn inherits_spec(tcx: TyCtxt, def_id: DefId) -> bool {
    let has_user_contract = |def_id| {
        ["requires", "ensures", "variant"]
            .into_iter()
            .any(|clause| creusot_clause_attrs(tcx, def_id, clause).next().is_some())
    };
    !has_user_contract(def_id)
        && !is_unspecified(tcx, def_id)
        && get_builtin(tcx, def_id).is_none()
        && tcx
            .trait_item_of(def_id)
            .is_some_and(|trait_id| has_user_contract(trait_id) && !is_unspecified(tcx, trait_id))
}

fn inherited_spec<'tcx, 'a>(
    ctx: &'a TranslationCtx<'tcx>,
    def_id: DefId,
    has_user_contract: bool,
) -> Option<(&'a PreSignature<'tcx>, GenericArgs<'tcx>)> {
    let res: Option<_> = try {
        let is_builtin = get_builtin(ctx.tcx, def_id).is_some();
        // FIXME: find a better place for these checks
        if has_user_contract && is_builtin {
            ctx.crash_and_error(
                ctx.def_span(def_id),
                "cannot specify both `builtin` and a contract on the same definition",
            );
        } else if has_user_contract || is_builtin {
            None?;
        }

        let assoc = ctx.opt_associated_item(def_id)?;
        let sig = ctx.sig(assoc.trait_item_def_id()?);
        if sig.contract.unspecified() || !sig.contract.has_user_contract() {
            None?;
        }

        let impl_id = assoc.impl_container(ctx.tcx)?;
        let trait_ref = ctx
            .impl_opt_trait_ref(impl_id)?
            .instantiate(ctx.tcx, erased_identity_for_item(ctx.tcx, impl_id))
            .skip_normalization();
        let subst =
            erased_identity_for_item(ctx.tcx, def_id).rebase_onto(ctx.tcx, impl_id, trait_ref.args);

        (sig, subst)
    };
    if is_logic(ctx.tcx, def_id) {
        assert_eq!(res.is_some(), inherits_spec(ctx.tcx, def_id));
    }
    res
}

pub(crate) fn contract_of<'tcx>(ctx: &TranslationCtx<'tcx>, def_id: DefId) -> PreSignature<'tcx> {
    let fn_name = ctx.opt_item_name(def_id);
    let fn_name = match &fn_name {
        Some(fn_name) => fn_name.as_str(),
        None => "closure",
    };

    let (inputs, output) = ctx.inputs_and_output(def_id);
    let subst = erased_identity_for_item(ctx.tcx, def_id);
    let mut contract = contract_clauses_of(ctx, def_id)
        .unwrap()
        .get_pre(ctx, fn_name, &inputs, !is_logic(ctx.tcx, def_id))
        .instantiate(ctx.tcx, subst)
        .skip_normalization();
    let has_user_contract = contract.has_user_contract();
    let unspecified = is_unspecified(ctx.tcx, def_id);
    if let Some(spec) = ctx.extern_spec(def_id) {
        assert!(!has_user_contract);
        // We do NOT normalize the contract here. See below.
        let sig = spec.to_sig();
        sig.contract.check_ensures_no_trigger(ctx);
        sig
    } else if let Some((spec, subst)) = inherited_extern_spec(ctx, def_id) {
        assert!(!has_user_contract);
        // We do NOT normalize the contract here: indeed, we do not have a valid non-redundant param
        // env for doing this. This is still valid because this contract is going to be substituted
        // and normalized in the caller context (such extern specs are only evaluated in the context
        // of a specific call).
        let mut sig = spec.to_sig();
        sig.contract.source = ContractSource::InheritedExtern;
        sig.contract.check_ensures_no_trigger(ctx);
        EarlyBinder::bind(ctx.tcx, sig).instantiate(ctx.tcx, subst).skip_normalization()
    } else if !unspecified
        && let Some((isig, isubst)) = inherited_spec(ctx, def_id, has_user_contract)
    {
        trace!("inherited spec for {def_id:?}");
        let icontract = &isig.contract;
        let (requires, ensures) =
            EarlyBinder::bind(ctx.tcx, (icontract.requires.clone(), icontract.ensures.clone()))
                .instantiate(ctx.tcx, isubst)
                .skip_normalization();
        let rename: HashMap<Ident, Ident> =
            isig.inputs.iter().zip(inputs.iter()).map(|(i, j)| (i.0.0, j.0.0)).collect();
        contract.requires = requires.subst(&rename);
        contract.ensures = ensures.subst(&rename);
        contract.source = ContractSource::Inherited;
        let purity = contract.purity;
        // Normalization may fail in implementations of extern traits
        // without extra bounds needed by their specifications; an
        // error will eventually be raised by `validate_traits`.
        let contract = contract.try_normalize(ctx, ctx.typing_env(def_id)).unwrap_or_else(|_| {
            ctx.tcx
                .dcx()
                .span_delayed_bug(ctx.def_span(def_id), "Failed to normalize inherited contract");
            PreContract::new(purity, ContractSource::Inherited)
        });
        let inputs = inputs.into();
        PreSignature { inputs, output, contract }
    } else if matches!(ctx.def_kind(def_id), DefKind::Ctor(..)) {
        contract.purity = ProgramPurity::Ghost;
        contract.source = ContractSource::Ctor;
        let inputs = inputs.into();
        PreSignature { inputs, output, contract }
    } else {
        if unspecified {
            // Allow #[unspecified] and #[logic_alias] together (remove the extra `ensures`).
            if contract.alias.is_some() {
                contract.ensures.pop();
            }
            // FIXME are aliases user contracts?
            // if has_user_contract {
            //     ctx.crash_and_error(
            //         ctx.def_span(def_id),
            //         "cannot specify both `unspecified` and a contract on the same definition",
            //     );
            // }
        }
        if ctx.non_creusot_crate(def_id.krate) || unspecified {
            assert_matches!(
                ctx.item_type(def_id),
                ItemType::Program | ItemType::Constant | ItemType::Logic { .. }
            );
            contract.source = ContractSource::Unspecified;
            contract.requires = vec![Condition {
                term: Term::false_(ctx.tcx),
                expl: format!("expl:{} requires false", fn_name),
            }];
        }
        if !matches!(ctx.item_type(def_id), ItemType::Logic { .. }) {
            contract.check_ensures_no_trigger(ctx);
        }
        let inputs = inputs.into();
        let contract = contract.normalize(ctx, ctx.typing_env(def_id));
        PreSignature { inputs, output, contract }
    }
}

impl<'tcx> ExternSpec<'tcx> {
    fn to_sig(&self) -> PreSignature<'tcx> {
        PreSignature {
            inputs: self.inputs.clone(),
            output: self.output,
            contract: self.contract.clone(),
        }
    }
}

/// A function signature, that can be either program or logic.
#[derive(Debug, Clone, TypeVisitable, TypeFoldable, TyDecodable, TyEncodable)]
pub(crate) struct PreSignature<'tcx> {
    pub(crate) inputs: Box<[(PIdent, Span, Ty<'tcx>)]>,
    pub(crate) output: Ty<'tcx>,
    pub(crate) contract: PreContract<'tcx>,
}

impl<'tcx> PreSignature<'tcx> {
    pub(crate) fn normalize_contract(
        mut self,
        ctx: &TranslationCtx<'tcx>,
        typing_env: TypingEnv<'tcx>,
    ) -> Self {
        self.contract = self.contract.normalize(ctx, typing_env);
        self
    }

    pub(crate) fn instantiate_and_normalize(
        self,
        ctx: &TranslationCtx<'tcx>,
        subst: GenericArgs<'tcx>,
        typing_env: TypingEnv<'tcx>,
    ) -> Self {
        let mut sig =
            EarlyBinder::bind(ctx.tcx, self).instantiate(ctx.tcx, subst).skip_normalization();
        sig.contract = sig.contract.normalize(ctx, typing_env);
        (sig.inputs, sig.output) = ctx
            .tcx
            .normalize_erasing_regions(typing_env, Unnormalized::new((sig.inputs, sig.output)));
        sig
    }

    pub(crate) fn terminates(&self) -> bool {
        use ProgramPurity::*;
        match self.contract.purity {
            Terminates | Ghost => true,
            Impure => false,
        }
    }
}

// Note: the result contains unnormalized types: all `TyKind::Alias` have their first field set to `IsRigid::No`.
// We cannot normalize them under the `TypingEnv` of `def_id` because we don't want to unfold RPITs.
pub(crate) fn pre_sig_of<'tcx>(ctx: &TranslationCtx<'tcx>, def_id: DefId) -> PreSignature<'tcx> {
    if ctx.def_kind(def_id) == DefKind::ConstParam {
        let contract = PreContract {
            indirect_trig: Box::new([]),
            variant: None,
            requires: vec![],
            ensures: vec![],
            alias: None,
            alias_id: None,
            purity: ProgramPurity::Ghost,
            source: ContractSource::ConstParam,
        };
        let output = ctx.type_of(def_id).no_bound_vars().unwrap();
        return PreSignature { inputs: Box::new([]), output, contract };
    }

    let mut presig = contract_of(ctx, def_id);

    if ctx.def_kind(def_id) == DefKind::Closure {
        let fn_ty = ctx.normalize_erasing_regions(
            ctx.typing_env(def_id),
            ctx.type_of(def_id).instantiate_identity(),
        );
        let subst = match fn_ty.kind() {
            TyKind::Closure(_, subst) => subst,
            TyKind::Coroutine(..) | TyKind::CoroutineClosure(..) => {
                ctx.crash_and_error(ctx.def_span(def_id), "async is not yet supported")
            }
            _ => unreachable!(),
        };
        let closure = subst.as_closure();
        let kind = closure.kind();
        let env_ty = ctx.closure_env_ty(fn_ty, kind, ctx.lifetimes.re_erased);

        let self_ = Term::var(name::self_(), env_ty);

        let self_pre = match kind {
            ClosureKind::Fn => self_.clone().shr_deref(),
            ClosureKind::FnMut => self_.clone().cur(),
            ClosureKind::FnOnce => self_.clone(),
        };
        let pre_subst = ClosSubst::pre_or_cur(ctx.tcx, def_id.expect_local(), self_pre);
        for pre in &mut presig.contract.requires {
            pre_subst.subst(ctx.tcx, &mut pre.term);
        }

        let post_subst = match kind {
            ClosureKind::FnOnce => {
                // If this is an FnOnce closure, then variables captured by value are
                // consumed by the closure, and thus we cannot refer to them in the post state.
                ClosSubst::post_owned(ctx.tcx, def_id.expect_local(), self_.clone(), repeat(None))
            }
            ClosureKind::FnMut => ClosSubst::post_ref(
                ctx.tcx,
                def_id.expect_local(),
                self_.clone().cur(),
                self_.clone().fin(),
            ),
            ClosureKind::Fn => ClosSubst::post_ref(
                ctx.tcx,
                def_id.expect_local(),
                self_.clone().shr_deref(),
                self_.clone().shr_deref(),
            ),
        };
        for post in &mut presig.contract.ensures {
            post_subst.subst(ctx.tcx, &mut post.1.term);
        }

        if kind == ClosureKind::FnMut {
            let args = closure.sig().inputs().map_bound(|tys| tys[0]);
            let args = ctx.instantiate_bound_regions_with_erased(args);

            let term = Term::call(
                ctx.tcx,
                ctx.typing_env(def_id),
                Intrinsic::HistInv.get(ctx),
                ctx.mk_args(&[args, env_ty.peel_refs()].map(GenericArg::from)),
                [self_.clone().cur(), self_.fin()],
            );
            let expl = "expl:closure hist_inv post".to_string();
            presig.contract.ensures.push((Box::new([]), Condition { term, expl }));
        };

        assert!(presig.contract.variant.is_none());
    }

    if def_id.is_local() {
        for &(input, span, _) in &presig.inputs {
            if input.0.name() == why3::Symbol::intern("result")
                && !matches!(
                    ctx.intrinsic(def_id),
                    Intrinsic::Postcondition
                        | Intrinsic::PostconditionMut
                        | Intrinsic::PostconditionOnce
                        | Intrinsic::HistInv
                        | Intrinsic::Precondition
                )
            {
                let hir = HirId::make_owner(def_id.expect_local());
                ctx.tcx.emit_node_span_lint(RESULT_PARAM, hir, span, Diagnostics::ResultParam);
            }
        }
    }

    ctx.erase_and_anonymize_regions(presig)
}

pub fn inputs_and_output<'tcx>(
    tcx: &TranslationCtx<'tcx>,
    def_id: DefId,
) -> (Box<[(PIdent, Span, Ty<'tcx>)]>, Ty<'tcx>) {
    let ty = tcx.type_of(def_id).instantiate_identity().skip_normalization();
    match ty.kind() {
        TyKind::FnDef(..) => {
            // Use this typing_env to avoid normalizing RPITs
            let typing_env = TypingEnv::non_body_analysis(tcx.tcx, def_id);
            // `fn_sig` does not return normalized types
            let sig = tcx.normalize_erasing_late_bound_regions(
                typing_env,
                tcx.fn_sig(def_id).instantiate_identity().skip_normalization(),
            );
            let idents = match tcx.def_kind(def_id) {
                DefKind::Ctor(..) => &vec![None; sig.inputs().len()],
                _ => tcx.fn_arg_idents(def_id),
            };
            let (result_index, mode_index) = match tcx.intrinsic(def_id) {
                Intrinsic::Postcondition | Intrinsic::PostconditionOnce => (Some(3), Some(4)),
                Intrinsic::PostconditionMut => (Some(4), Some(5)),
                Intrinsic::Precondition => (None, Some(3)),
                _ => (None, None),
            };
            let inputs = idents
                .iter()
                .cloned()
                .zip(sig.inputs().iter().cloned())
                .zip(1..) // We start numbering from 1 to match locals numbering (_0 is the return value)
                .map(|((ident, ty), ix)| match ident {
                    _ if Some(ix) == result_index => (name::result().into(), DUMMY_SP, ty),
                    _ if Some(ix) == mode_index => {
                        assert_eq!(ty, tcx.mode_ty());
                        (name::mode().into(), DUMMY_SP, ty)
                    }
                    Some(rustc_span::Ident { name, span }) => {
                        let name = name.as_str();
                        let ident = if name.is_empty() || name == "_" {
                            Ident::fresh(tcx.crate_name(), format!("_{ix}"))
                        } else {
                            Ident::fresh(tcx.crate_name(), lowercase_prefix("v_", name))
                        };
                        (ident.into(), span, ty)
                    }
                    None => (Ident::fresh(tcx.crate_name(), format!("_{ix}")).into(), DUMMY_SP, ty),
                })
                .collect::<Box<[_]>>();
            (inputs, sig.output())
        }
        TyKind::Closure(_, subst) => {
            let sig = tcx.instantiate_bound_regions_with_erased(
                tcx.signature_unclosure(subst.as_closure().sig(), Safety::Safe),
            );
            let env_ty = tcx.closure_env_ty(ty, subst.as_closure().kind(), tcx.lifetimes.re_erased);
            let closure_env = (name::self_().into(), tcx.def_span(def_id), env_ty);
            let names = tcx.fn_arg_idents(def_id).iter().cloned();
            let inputs = std::iter::once(closure_env)
                .chain(names.zip(sig.inputs().iter().cloned()).enumerate().map(
                    |(ix, (ident, ty))| match ident {
                        Some(rustc_span::Ident { name, span }) => {
                            let name = name.as_str();
                            let ident = if name.is_empty() || name == "_" {
                                Ident::fresh(tcx.crate_name(), format!("_{ix}"))
                            } else {
                                Ident::fresh(tcx.crate_name(), lowercase_prefix("v_", name))
                            };
                            (ident.into(), span, ty)
                        }
                        None => {
                            (Ident::fresh(tcx.crate_name(), format!("_{ix}")).into(), DUMMY_SP, ty)
                        }
                    },
                ))
                .collect();
            (inputs, sig.output())
        }
        _ => ([].into(), tcx.type_of(def_id).instantiate_identity().skip_normalization()),
    }
}

mod borrows;
mod liveness_no_drop;
mod no_guarded_move;
mod not_final_places;
mod resolve;

use std::{
    collections::{HashMap, HashSet},
    iter,
};

use borrows::*;
use liveness_no_drop::*;
use not_final_places::NotFinalPlaces;
use rustc_abi::{FieldIdx, VariantIdx};
use rustc_borrowck::consumers::TwoPhaseActivation::ActivatedAt;
use rustc_hir::{
    HirId,
    def_id::{DefId, LocalDefId},
};
use rustc_index::{Idx as _, bit_set::MixedBitSet};
use rustc_macros::{TyDecodable, TyEncodable};
use rustc_middle::{
    mir::{self, BasicBlock, Local, Location, Place, traversal, visit::Visitor},
    ty::{self, TyCtxt, TypingEnv},
};
use rustc_mir_dataflow::{
    Analysis as _, ResultsCursor,
    impls::MaybeUninitializedPlaces,
    move_paths::{HasMoveData, LookupResult, MoveData, MovePathIndex},
    on_all_children_bits,
};
use rustc_type_ir::{ClosureKind, TyKind};
use why3::Ident;

use crate::{
    analysis::{
        no_guarded_move::GuardedMoveVisitor,
        resolve::{HasMoveDataExt as _, Resolver},
    },
    backend::{closures::ClosSubst, ty_inv::is_tyinv_trivial},
    callbacks::{self, BorrowckBody},
    contracts_items::{is_erasure, is_snapshot_closure, is_spec},
    ctx::{HasTyCtxt, TranslationCtx},
    extended_location::ExtendedLocation,
    gather_spec_closures::{
        InvariantsAndVariants, SpecClosures, corrected_invariant_names_and_locations,
    },
    naming::lowercase_prefix,
    translation::{
        fmir::{self, BorrowKind, LocalKind},
        function::Assertion,
        pearlite::{Substable, Term, TermKind},
    },
    util::Orphan,
};

#[derive(TyEncodable, TyDecodable, Clone, Debug)]
pub enum ResolvedPlace<'tcx> {
    All(Place<'tcx>),
    PrivateFields(Place<'tcx>),
    Invariant(Place<'tcx>),
}

type Resolves<'tcx> = Vec<ResolvedPlace<'tcx>>;
type DerefPos = usize;

/// Information computed by this analysis.
#[derive(TyEncodable, TyDecodable, Clone, Debug)]
pub struct BorrowData<'tcx> {
    /// Resolves before each statement and terminator
    ///
    /// For `Call` terminators, they are split in a `Call` statement and a `Goto` terminator,
    /// each corresponding to an entry in `resolved_at`.
    /// The `Location` of the original MIR `Call` terminator becomes the `Location` of the FMIR
    /// `Call` statement, and the successor `Location` is the FMIR `Goto` terminator.
    resolved_at: HashMap<Orphan<Location>, Resolves<'tcx>>,
    resolved_between_blocks:
        HashMap<Orphan<BasicBlock>, HashMap<Orphan<BasicBlock>, Resolves<'tcx>>>,
    /// Locations where final borrows are created.
    final_borrows: HashMap<Orphan<Location>, DerefPos>,
    /// Locations where two-phase borrows are created.
    /// We will use this to delay the creation of two-phase borrows in our translation.
    two_phases_created: HashSet<Orphan<Location>>,
    /// Locations where two-phase borrows are activated, with the lhs, rhs of the borrow assignment, and whether the borrow is final
    two_phases_activated: HashMap<Orphan<Location>, Vec<(Place<'tcx>, Place<'tcx>, BorrowKind)>>,
}

impl<'tcx> BorrowData<'tcx> {
    pub fn new(borrow_set: &rustc_borrowck::consumers::BorrowSet<'tcx>) -> Self {
        // Collect two-phase borrows
        let mut two_phases_created = HashSet::new();
        let mut two_phases_activated: HashMap<
            Orphan<Location>,
            Vec<(Place<'tcx>, Place<'tcx>, BorrowKind)>,
        > = HashMap::new();

        for borrow in borrow_set.iter() {
            let ActivatedAt(activated) = borrow.activation_location() else {
                continue;
            };
            two_phases_created.insert(Orphan(borrow.reserve_location()));
            // The `BorrowKind` (third component of the triple) is a dummy value to be set by the analysis.
            two_phases_activated.entry(Orphan(activated)).or_default().push((
                borrow.assigned_place(),
                borrow.borrowed_place(),
                BorrowKind::Mut,
            ));
        }

        BorrowData {
            resolved_at: HashMap::new(),
            resolved_between_blocks: HashMap::new(),
            two_phases_created,
            two_phases_activated,
            final_borrows: HashMap::new(),
        }
    }

    pub(crate) fn remove_resolved_between_blocks(
        &mut self,
        bb: BasicBlock,
    ) -> Option<HashMap<Orphan<BasicBlock>, Resolves<'tcx>>> {
        self.resolved_between_blocks.remove(&Orphan(bb))
    }

    pub(crate) fn remove_resolved_places_at(&mut self, loc: Location) -> Resolves<'tcx> {
        self.resolved_at.remove(&Orphan(loc)).unwrap_or(vec![])
    }

    fn insert_final_borrow(&mut self, loc: Location, deref_pos: usize) {
        self.final_borrows.insert(Orphan(loc), deref_pos);
    }

    pub(crate) fn is_final_at(&self, loc: Location) -> fmir::BorrowKind {
        self.final_borrows
            .get(&Orphan(loc))
            .copied()
            .map_or(fmir::BorrowKind::Mut, fmir::BorrowKind::Final)
    }

    pub(crate) fn is_two_phases_at(&self, loc: Location) -> bool {
        self.two_phases_created.contains(&Orphan(loc))
    }

    pub(crate) fn remove_two_phases_activated_at(
        &mut self,
        loc: Location,
    ) -> Vec<(Place<'tcx>, Place<'tcx>, BorrowKind)> {
        self.two_phases_activated.remove(&Orphan(loc)).unwrap_or(vec![])
    }
}

/// Pearlite terms that appear in a body and metadata about its variables.
pub(crate) struct BodySpecs<'tcx> {
    /// Invariants placed at the beginning of their respective loops.
    ///
    /// The string is a description for Why3.
    pub(crate) invariants: HashMap<BasicBlock, Vec<(String, Term<'tcx>)>>,
    /// Variants placed at the beginning of their respective loops.
    pub(crate) variants: HashMap<BasicBlock, Term<'tcx>>,
    /// Invariants to translate as assertions.
    pub(crate) invariant_assertions: HashMap<DefId, (Term<'tcx>, String)>,
    /// Map of the `proof_assert!` blocks to their translated version.
    pub(crate) assertions: HashMap<DefId, Assertion<'tcx>>,
    /// Map of the `snapshot!` blocks to their translated version.
    pub(crate) snapshots: HashMap<DefId, Term<'tcx>>,
    pub(crate) erased_locals: MixedBitSet<Local>,
}

impl<'tcx> BodySpecs<'tcx> {
    fn empty() -> Self {
        BodySpecs {
            invariants: HashMap::new(),
            variants: HashMap::new(),
            invariant_assertions: HashMap::new(),
            assertions: HashMap::new(),
            snapshots: HashMap::new(),
            erased_locals: MixedBitSet::new_empty(0),
        }
    }

    pub fn from_body(ctx: &TranslationCtx<'tcx>, body: &mir::Body<'tcx>) -> Self {
        let mut erased_locals = MixedBitSet::new_empty(body.local_decls.len());
        for (local, decl) in body.local_decls.iter_enumerated() {
            if let ty::TyKind::Closure(def_id, _) = decl.ty.peel_refs().kind()
                && (is_spec(ctx.tcx, *def_id) || is_erasure(ctx.tcx, *def_id))
            {
                erased_locals.insert(local);
            }
        }
        let InvariantsAndVariants { invariants, variants, assertions: invariant_assertions } =
            corrected_invariant_names_and_locations(ctx, body);
        let SpecClosures { assertions, snapshots } = SpecClosures::collect(ctx, body);
        BodySpecs {
            invariants,
            variants,
            invariant_assertions,
            assertions,
            snapshots,
            erased_locals,
        }
    }
}

/// Read-only context for `Analysis`.
/// This provides information about variables in Pearlite terms (assertions, snapshots, invariants).
pub struct AnalysisEnv<'a, 'tcx> {
    tree: fmir::ScopeTree,
    locals: &'a HashMap<Local, Ident>,
    /// The substitution that replaces Term::Capture(xxx) into the corresponding projection
    clos_subst: Option<ClosSubst<'tcx>>,
}

impl<'a, 'tcx> AnalysisEnv<'a, 'tcx> {
    fn new(
        tree: fmir::ScopeTree,
        locals: &'a HashMap<Local, Ident>,
        clos_subst: Option<ClosSubst<'tcx>>,
    ) -> Self {
        AnalysisEnv { tree, locals, clos_subst }
    }

    /// Construct a substitution for an inline Pearlite expression (`proof_assert`, `snapshot`).
    /// Pearlite identifiers come from HIR (`HirId`), which must correspond to locals in the middle of a MIR body.
    /// The `places` argument is constructed by `ScopeTree::visible_places`.
    ///
    /// This substitution can't just be represented as a `HashMap` because at this point we don't know its keys,
    /// which are the free variables of the Pearlite expression.
    fn inline_pearlite_subst(
        &self,
        tcx: TyCtxt<'tcx>,
        scope: mir::SourceScope,
    ) -> impl Fn(HirId) -> Option<TermKind<'tcx>> {
        let places = self.tree.visible_locals(scope);
        move |var| {
            let ident2 = tcx.hir_ident(var);
            match places.get(&ident2) {
                Some(Some(pid)) => Some(TermKind::Var(*pid)),
                Some(None) => panic!("Place found for {:?} is a capture", ident2),
                None => panic!("No place found for {:?}", ident2),
            }
        }
    }

    fn check_use_in_logic(
        &self,
        term: &Term<'tcx>,
        tcx: TyCtxt<'tcx>,
        move_data: &MoveData<'tcx>,
        bad_vars: &MixedBitSet<MovePathIndex>,
    ) {
        // TODO: We should refine this check to consider places and not only locals
        let free_vars = term.free_vars();
        for f in bad_vars.iter() {
            if let Some(ident) =
                move_data.move_paths[f].place.as_local().and_then(|l| self.locals.get(&l))
                && free_vars.contains(ident)
            {
                let msg = format!(
                    "Use of borrowed or uninitialized variable {}",
                    ident.name().to_string()
                );
                tcx.crash_and_error(term.span, msg);
            }
        }
    }
}

/// The main analysis struct.
pub struct Analysis<'a, 'tcx> {
    analysis_env: AnalysisEnv<'a, 'tcx>,
    resolver: Resolver<'a, 'tcx>,
    typing_env: TypingEnv<'tcx>,
    /// Places to resolve before and after the current statement
    current_resolved: Resolves<'tcx>,
    not_final_places: ResultsCursor<'a, 'tcx, NotFinalPlaces<'a, 'tcx>>,
    /// `&mut` because we also rename assertions here
    body_specs: &'a mut BodySpecs<'tcx>,
    data: BorrowData<'tcx>,
}

impl<'a, 'tcx> HasTyCtxt<'tcx> for Analysis<'a, 'tcx> {
    fn tcx(&self) -> TyCtxt<'tcx> {
        self.resolver.tcx()
    }
}

impl<'a, 'tcx> HasMoveData<'tcx> for Analysis<'a, 'tcx> {
    fn move_data(&self) -> &MoveData<'tcx> {
        self.resolver.move_data()
    }
}

fn local_typing_env(tcx: TyCtxt<'_>, def_id: DefId) -> TypingEnv<'_> {
    let param_env = tcx.param_env(def_id);
    let typing_mode = ty::TypingMode::post_borrowck_analysis(tcx, def_id.as_local().unwrap());
    TypingEnv::new(param_env, typing_mode)
}

impl<'a, 'tcx> Analysis<'a, 'tcx> {
    pub fn new(
        ctx: &'a TranslationCtx<'tcx>,
        analysis_env: AnalysisEnv<'a, 'tcx>,
        body: &'a BorrowckBody<'tcx>,
        body_specs: &'a mut BodySpecs<'tcx>,
        move_data: &'a MoveData<'tcx>,
    ) -> Self {
        Self {
            analysis_env,
            typing_env: local_typing_env(ctx.tcx, body.body.source.def_id()),
            resolver: Resolver::new(
                ctx,
                &body.body,
                &body.borrow_set,
                &body.borrows_out_of_scope_at_location,
                move_data,
            ),
            current_resolved: Default::default(),
            not_final_places: NotFinalPlaces::new(ctx.tcx, &body.body)
                .iterate_to_fixpoint(ctx.tcx, &body.body, None)
                .into_results_cursor(&body.body),
            data: BorrowData::new(&body.borrow_set),
            body_specs,
        }
    }

    fn body(&self) -> &mir::Body<'tcx> {
        self.resolver.body
    }

    // When performing an assignment, we are overwriting the destination place, so we may need to resolve
    // it before the assignment, except if it has already been resolved or if it is uninitialized.
    fn resolve_before_assignment(&mut self, loc: Location, destination: Place<'tcx>) {
        let (need_mid, resolved_mid) =
            self.resolver.need_resolve_resolved_places_at(ExtendedLocation::Mid(loc));
        match self.move_data().rev_lookup.find(destination.as_ref()) {
            LookupResult::Parent(None) => {
                // for the kind of move data we ask, all the locals should be move paths, so
                // we know we find something here.
                unreachable!()
            }
            LookupResult::Parent(Some(mp)) => {
                // There are two cases that can lead us here:
                // - Either we are writing inside a mutable borrow. In that case, we always have to
                //   resolve the destination place, because the usual resolution mechanism never
                //   resolves under mutable borrows. Note also that since we are writting in a
                //   mutable borrow, that mutable borrow cannot be already resolved, and therefore
                //   `need_mid.contains(mp)` is true.
                // - Or we are writing in a place which is not a move path (e.g., array index). In
                //   that case, my understanding is that mp is necessarily initialized (otherwise the
                //   write is rejected). So we do the resolution iff `need_mid.contains(mp)`
                //   (because otherwise it is already resolved).
                // Both cases are handled by the same test.

                // Make sure mp is initialized
                assert!(resolved_mid.contains(mp) == !need_mid.contains(mp));

                if need_mid.contains(mp) {
                    self.emit_resolve(destination);
                }
            }
            LookupResult::Exact(mp) => {
                // need_mid contains exactly the set of places that needs to be resolved at some
                // point in the future. But the place we are writting to is going to be overwritten,
                // so it is the last chance to do this resolution.
                // So the children of mp that are in need_mid are exactly those that we have to
                // resolve.
                let mut to_resolve = self.empty_bitset();
                on_all_children_bits(self.move_data(), mp, |mp| {
                    if need_mid.contains(mp) {
                        to_resolve.insert(mp);
                    }
                });
                self.resolve_places(to_resolve, &resolved_mid);
            }
        }
    }

    /// After an assignment, we may have to resolve the place we are writing to, because it is not
    /// live. This function detects this case and inserts the needed resolve.
    fn resolve_after_assignment(&mut self, next_loc: Location, destination: Place<'tcx>) {
        let resolved_next = self.resolver.resolved_places_at(ExtendedLocation::Start(next_loc));
        match self.move_data().rev_lookup.find(destination.as_ref()) {
            LookupResult::Parent(None) => {
                // for the kind of move data we ask, all the locals should be move paths, so
                // we know we find something here.
                unreachable!()
            }
            LookupResult::Parent(Some(mp)) => {
                // We have written to a place which is not a move path. We check if the move path should be
                // resolved after the statement. If yes, then we resolve it.
                if resolved_next.contains(mp) {
                    if let Some(pl) = self.deferred_inv_check(mp, |imp| imp == mp, &resolved_next) {
                        self.current_resolved.push(ResolvedPlace::Invariant(pl));
                    }
                    self.emit_resolve(self.move_data().move_paths[mp].place);
                }
            }
            LookupResult::Exact(mp) => {
                // We have written to a place which is a move path. Each of the sub-move paths may need to be
                // resolved. We check that, and resolve if appropriate.
                let mut to_resolve = self.empty_bitset();
                on_all_children_bits(self.move_data(), mp, |imp| {
                    if resolved_next.contains(imp) {
                        to_resolve.insert(imp);
                    }
                });
                self.resolve_places(to_resolve, &resolved_next);
            }
        }
    }

    fn emit_resolve(&mut self, pl: Place<'tcx>) {
        self.current_resolved.push(ResolvedPlace::All(pl));
    }

    /// A struct whose fields are all transparent and which dies while some of its fields are
    /// still live is only resolved partially, without checking its invariant (e.g., that of
    /// `Guarded`). That check is done when its last live descendant dies.
    ///
    /// `mp` is dying now, as are the places satisfying `dying`. This returns the topmost
    /// ancestor of `mp` whose invariant must therefore be checked now, if any. Checking only
    /// the topmost one is enough, since the invariant of a value implies that of its fields.
    fn deferred_inv_check(
        &self,
        mp: MovePathIndex,
        dying: impl Fn(MovePathIndex) -> bool,
        resolved: &MixedBitSet<MovePathIndex>,
    ) -> Option<Place<'tcx>> {
        let mut res = None;
        let mut parent = self.move_data().move_paths[mp].parent;
        while let Some(anc) = parent {
            parent = self.move_data().move_paths[anc].parent;
            let mut all_dead = true;
            on_all_children_bits(self.move_data(), anc, |imp| {
                if !dying(imp) && !resolved.contains(imp) {
                    all_dead = false
                }
            });
            if !all_dead {
                // `anc` has a live descendant, and so do its ancestors.
                break;
            }
            if dying(anc) {
                // `anc` is fully resolved now, which checks its invariant.
                res = None;
            } else {
                let pl = self.move_data().move_paths[anc].place;
                if self.needs_deferred_inv_check(pl) {
                    res = Some(pl);
                }
            }
        }
        res
    }

    /// Whether `pl` is a struct with a non-trivial invariant and only transparent fields.
    /// Such a struct may be resolved partially without its invariant being checked
    /// (there is no `PrivateFields` resolve for it), so the check must be done separately.
    fn needs_deferred_inv_check(&self, pl: Place<'tcx>) -> bool {
        if self.body_specs.erased_locals.contains(pl.local) {
            return false;
        }
        let tcx = self.tcx();
        let scope = self.body().source.def_id();
        let ty = pl.ty(&self.body().local_decls, tcx).ty;
        let TyKind::Adt(adt_def, _) = ty.kind() else { return false };
        adt_def.is_struct()
            && adt_def
                .non_enum_variant()
                .fields
                .iter()
                .all(|fd| self.resolver.ctx.field_is_transparent_from(fd, scope))
            && !is_tyinv_trivial(self.resolver.ctx, scope, self.typing_env, ty, tcx.def_span(scope))
    }

    /// We try to coalesce resolutions for places, if possible
    /// TODO: We may actually want to do the opposite: resolve as deeply as possible,
    /// but taking care of type opacity and recursive types.
    fn resolve_places(
        &mut self,
        to_resolve: MixedBitSet<MovePathIndex>,
        resolved: &MixedBitSet<MovePathIndex>,
    ) {
        use ResolvedPlace::*;
        // Set of places that we resolvee because they are in to_resolve, and all their children
        // are either in to_resolve or in resolved
        let mut to_resolve_full = to_resolve.clone();
        for mp in to_resolve.iter() {
            let mut all_children = true;
            on_all_children_bits(self.move_data(), mp, |imp| {
                if !to_resolve.contains(imp) && !resolved.contains(imp) {
                    all_children = false
                }
            });
            if all_children {
                on_all_children_bits(self.move_data(), mp, |imp| {
                    if mp != imp {
                        to_resolve_full.remove(imp);
                    }
                });
            } else {
                to_resolve_full.remove(mp);
            }
        }

        let mut inv_checks = vec![];
        for mp in to_resolve.iter() {
            if let Some(pl) = self.deferred_inv_check(mp, |imp| to_resolve.contains(imp), resolved)
                && !inv_checks.contains(&pl)
            {
                inv_checks.push(pl);
            }
        }

        // to_resolve_partial contains places that we want to resolve paritally. I.e., some of their
        // children should not be resolved.
        // For these places, we resolve all the fields which are not registered as move paths
        let mut to_resolve_partial = to_resolve;
        let mut res = vec![];
        for mp in to_resolve_full.iter() {
            on_all_children_bits(self.move_data(), mp, |imp| {
                to_resolve_partial.remove(imp);
            });
            let pl = self.move_data().move_paths[mp].place;
            if !self.body_specs.erased_locals.contains(pl.local) {
                res.push(All(pl));
            }
        }

        let mut res_partial = vec![];
        for mp in to_resolve_partial.iter() {
            let pl = self.move_data().move_paths[mp].place;
            if self.body_specs.erased_locals.contains(pl.local) {
                continue;
            }
            let tcx = self.tcx();
            let ty = pl.ty(&self.body().local_decls, tcx);
            use TyKind::*;
            match ty.ty.kind() {
                Adt(adt_def, subst) => {
                    if adt_def.is_box() {
                        res_partial.push(All(tcx.mk_place_deref(pl)));
                    } else if adt_def.is_enum() {
                        if let Some(vid) = ty.variant_index {
                            let var = adt_def.variant(vid);
                            for (fi, fd) in var.fields.iter_enumerated() {
                                let ty = tcx
                                    .normalize_erasing_regions(self.typing_env, fd.ty(tcx, *subst));
                                res_partial.push(All(tcx.mk_place_field(pl, fi, ty)));
                            }
                        } else {
                            for (i, _var) in adt_def.variants().iter().enumerate() {
                                res_partial.push(All(tcx.mk_place_downcast(
                                    pl,
                                    *adt_def,
                                    VariantIdx::new(i),
                                )))
                            }
                        }
                    } else {
                        let mut has_priv = false;
                        for (fi, fd) in adt_def.non_enum_variant().fields.iter_enumerated() {
                            if self
                                .resolver
                                .ctx
                                .field_is_transparent_from(fd, self.body().source.def_id())
                            {
                                let ty = tcx
                                    .normalize_erasing_regions(self.typing_env, fd.ty(tcx, *subst));
                                res_partial.push(All(tcx.mk_place_field(pl, fi, ty)));
                            } else {
                                has_priv = true;
                            }
                        }
                        if has_priv {
                            res_partial.push(PrivateFields(pl));
                        }
                    }
                }

                Tuple(tys) => {
                    for (i, ty) in tys.iter().enumerate() {
                        res_partial.push(All(tcx.mk_place_field(pl, FieldIdx::new(i), ty)));
                    }
                }

                Closure(_did, substs) => {
                    for (i, ty) in substs.as_closure().upvar_tys().iter().enumerate() {
                        res_partial.push(All(tcx.mk_place_field(pl, FieldIdx::new(i), ty)));
                    }
                }

                Array(_, _)
                | Slice(_)
                | Pat(_, _)
                | Bool
                | Char
                | Int(_)
                | Uint(_)
                | Float(_)
                | Foreign(_)
                | Str
                | RawPtr(_, _)
                | Alias(_, _)
                | Param(_)
                | Bound(_, _)
                | Placeholder(_)
                | Infer(_)
                | Error(_)
                | Ref(_, _, _)
                | FnDef(_, _)
                | FnPtr(..)
                | Dynamic(_, _)
                | CoroutineClosure(_, _)
                | Coroutine(_, _)
                | CoroutineWitness(_, _)
                | Never
                | UnsafeBinder(_)
                | View(..) => unreachable!("{}", ty.ty),
            }
        }

        res.extend(res_partial.into_iter().filter(|pl| {
            if let All(pl) = pl {
                !matches!(
                    self.resolver.move_data().rev_lookup.find(pl.as_ref()),
                    LookupResult::Exact(_)
                )
            } else {
                true
            }
        }));
        res.extend(inv_checks.into_iter().map(Invariant));

        // TODO determine resolution order based on outlives relation?
        res.sort_by_key(|pl| match pl {
            All(p) | PrivateFields(p) | Invariant(p) => p.local,
        });
        self.current_resolved.extend(res.into_iter().rev());
    }

    fn resolve_places_between_blocks(&mut self, bb: BasicBlock) {
        let pred_blocks = &self.resolver.body.basic_blocks.predecessors()[bb];
        if pred_blocks.is_empty() {
            return;
        }
        let resolved_between = pred_blocks
            .iter()
            .map(|&pred| self.resolver.resolved_places_between_blocks(pred, bb))
            .collect::<Vec<_>>();

        // If we have multiple predecessors (join point) but all of them agree on the deaths, then don't introduce a dedicated block.
        if resolved_between.windows(2).all(|r| r[0] == r[1]) {
            let r = resolved_between.into_iter().next().unwrap();
            self.resolve_places(r.0, &r.1);
            return;
        }
        for (pred, resolved) in iter::zip(pred_blocks, resolved_between) {
            // If no resolves occured in block transition then skip entirely
            if resolved.0.is_empty() {
                continue;
            };
            // Otherwise, we emit the resolves and move them to a standalone block.
            self.resolve_places(resolved.0, &resolved.1);
            let current_resolved = std::mem::take(&mut self.current_resolved);
            self.data
                .resolved_between_blocks
                .entry(Orphan(*pred))
                .or_insert(HashMap::new())
                .insert(Orphan(bb), current_resolved);
        }
    }

    fn store_resolved_before(&mut self, loc: Location) {
        assert!(!self.data.resolved_at.contains_key(&Orphan(loc)));
        if !self.current_resolved.is_empty() {
            let resolved = std::mem::take(&mut self.current_resolved);
            self.data.resolved_at.insert(Orphan(loc), resolved);
        }
    }

    /// Entry point of the analysis
    fn run(&mut self) {
        GuardedMoveVisitor { ctx: self.resolver.ctx, body: self.body() }.visit_body(self.body());
        for (bb, bbd) in traversal::reverse_postorder(self.resolver.body) {
            if bbd.is_cleanup {
                continue;
            }
            let tcx = self.tcx();
            let mut variants_and_invariants = self
                .body_specs
                .invariants
                .get_mut(&bb)
                .into_iter()
                .flatten()
                .map(|(_, term)| term)
                .chain(self.body_specs.variants.get_mut(&bb))
                .peekable();
            if variants_and_invariants.peek().is_some() {
                let bad_vars = self.resolver.bad_vars_at(bb.start_location());
                let scope = self.resolver.body.source_info(bb.start_location()).scope;
                let subst = self.analysis_env.inline_pearlite_subst(tcx, scope);
                for term in variants_and_invariants {
                    term.subst_mut(&subst);
                    if let Some(s) = &self.analysis_env.clos_subst {
                        s.subst(tcx, term);
                    }
                    self.analysis_env.check_use_in_logic(
                        term,
                        tcx,
                        self.resolver.move_data(),
                        &bad_vars,
                    );
                }
            }
            self.resolve_places_between_blocks(bb);
            if bb == mir::START_BLOCK {
                let resolved =
                    self.resolver.resolved_places_at(ExtendedLocation::Start(Location::START));
                self.resolve_places(resolved.clone(), &resolved)
            }
            let mut loc = bb.start_location();
            for statement in &bbd.statements {
                self.analyze_statement(statement, loc);
                loc = loc.successor_within_block();
            }
            self.analyze_terminator(&bbd.terminator, loc);
        }
    }

    fn analyze_statement(&mut self, statement: &mir::Statement<'tcx>, loc: Location) {
        self.update_final_two_phases(loc);
        use mir::StatementKind::*;
        match statement.kind {
            Assign((pl, ref rvalue)) => {
                self.analyze_assign(rvalue, loc, statement.source_info);

                // We first evaluate the RHS and resolve places that need to be resolved after RHS eval.
                let (need, resolved) =
                    self.resolver.resolved_places_during(ExtendedLocation::Mid(loc));
                self.resolve_places(need, &resolved);

                // And THEN we handle the assignment itself, which may needs special care.
                self.resolve_before_assignment(loc, pl);
                self.store_resolved_before(loc);
                self.resolve_after_assignment(loc.successor_within_block(), pl);
            }
            // All these instructions are no-ops in the dynamic semantics, but may trigger resolution
            Nop
            | StorageDead(_)
            | StorageLive(_)
            | FakeRead(_)
            | AscribeUserType(_, _)
            | Coverage(_)
            | PlaceMention(_)
            | ConstEvalCounter
            | BackwardIncompatibleDropHint { .. } => {
                let (mut need, resolved) =
                    self.resolver.resolved_places_during(ExtendedLocation::End(loc));
                if let StorageDead(local) | StorageLive(local) = statement.kind {
                    // These instructions signal that a local goes out of scope. We resolve any needed
                    // move path it contains. These are typically frozen places.
                    let (need_start, _) =
                        self.resolver.need_resolve_resolved_places_at(ExtendedLocation::Start(loc));
                    for mp in need_start.clone().iter() {
                        if self.resolver.move_data().base_local(mp) == local {
                            need.insert(mp);
                        }
                    }
                }
                self.resolve_places(need, &resolved);
                self.store_resolved_before(loc);
            }
            SetDiscriminant { .. } | Intrinsic(_) => unimplemented!(),
        }
    }

    fn analyze_assign(&mut self, rvalue: &mir::Rvalue<'tcx>, loc: Location, si: mir::SourceInfo) {
        let tcx = self.tcx();
        if let mir::Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, pl) = rvalue
            && !self.is_two_phases(loc)
        {
            self.check_final(pl, loc)
        }
        if let mir::Rvalue::Aggregate(mir::AggregateKind::Closure(def_id, _), _) = rvalue
            && let Some(term) = self
                .body_specs
                .invariant_assertions
                .get_mut(def_id)
                .map(|(term, _)| term)
                .or_else(|| self.body_specs.assertions.get_mut(def_id).map(|a| &mut a.term))
        {
            let bad_vars = self.resolver.bad_vars_at(loc);
            let subst = self.analysis_env.inline_pearlite_subst(tcx, si.scope);
            term.subst_mut(&subst);
            self.analysis_env.clos_subst.iter().for_each(|s| s.subst(tcx, term));
            self.analysis_env.check_use_in_logic(term, tcx, &self.resolver.move_data(), &bad_vars);
        }
    }

    fn analyze_terminator(&mut self, terminator: &mir::Terminator<'tcx>, loc: Location) {
        self.update_final_two_phases(loc);
        use mir::TerminatorKind::*;
        match terminator.kind {
            Return => {
                let (mut need, resolved) =
                    self.resolver.need_resolve_resolved_places_at(ExtendedLocation::Start(loc));
                // do not resolve return local
                for mp in need.clone().iter() {
                    if self.move_data().base_local(mp) == Local::from_usize(0) {
                        need.remove(mp);
                    }
                }
                self.resolve_places(need, &resolved);
            }
            Call { ref func, destination, target, fn_span, .. } => {
                // If this is a snapshot, check that it doesn't use uninitialized or borrowed variables
                let &TyKind::FnDef(_fun_def_id, subst) = func.ty(self.body(), self.tcx()).kind()
                else {
                    self.fatal_error(fn_span, "unsupported function call type").emit_fatal()
                };
                if let Some(ty) = subst.no_bound_vars().unwrap().get(1)
                    && let ty::GenericArgKind::Type(ty) = ty.kind()
                    && let &ty::TyKind::Closure(def_id, _) = ty.kind()
                    && is_snapshot_closure(self.tcx(), def_id)
                {
                    let tcx = self.tcx();
                    let term = self.body_specs.snapshots.get_mut(&def_id).unwrap();
                    let bad_vars = self.resolver.bad_vars_at(loc);
                    let subst =
                        self.analysis_env.inline_pearlite_subst(tcx, terminator.source_info.scope);
                    term.subst_mut(&subst);
                    if let Some(s) = &self.analysis_env.clos_subst {
                        s.subst(tcx, term);
                    }
                    self.analysis_env.check_use_in_logic(
                        term,
                        tcx,
                        &self.resolver.move_data(),
                        &bad_vars,
                    );
                }

                // We first evaluate the parameters and resolve places that need to be resolved after RHS eval.
                let (need, resolved) =
                    self.resolver.resolved_places_during(ExtendedLocation::Mid(loc));
                self.resolve_places(need, &resolved);

                // And THEN we handle the return var assignment, which may needs special care.
                self.resolve_before_assignment(loc, destination);
                if let Some(tgt) = target {
                    self.store_resolved_before(loc);
                    self.resolve_after_assignment(tgt.start_location(), destination);
                    self.store_resolved_before(loc.successor_within_block());
                    return;
                }
            }
            Drop { place, .. } => {
                // place may need to be resolved since it may be frozen.
                if let LookupResult::Exact(mp) = self.move_data().rev_lookup.find(place.as_ref()) {
                    let (need_start, resolved) =
                        self.resolver.need_resolve_resolved_places_at(ExtendedLocation::Start(loc));
                    let mut to_resolve = self.resolver.empty_bitset();
                    on_all_children_bits(self.move_data(), mp, |mpi| {
                        if need_start.contains(mpi) {
                            to_resolve.insert(mpi);
                        }
                    });
                    self.resolve_places(to_resolve, &resolved);
                }
                let (need, resolved) =
                    self.resolver.resolved_places_during(ExtendedLocation::End(loc));
                self.resolve_places(need, &resolved)
            }
            Goto { .. }
            | SwitchInt { .. }
            | Unreachable
            | Assert { .. }
            | FalseEdge { .. }
            | FalseUnwind { .. } => {
                let (need, resolved) =
                    self.resolver.resolved_places_during(ExtendedLocation::End(loc));
                self.resolve_places(need, &resolved)
            }
            UnwindResume | UnwindTerminate(_) => unreachable!(),
            TailCall { .. } | Yield { .. } | CoroutineDrop | InlineAsm { .. } => unimplemented!(),
        }
        self.store_resolved_before(loc);
    }

    fn is_two_phases(&self, loc: Location) -> bool {
        self.data.two_phases_created.contains(&Orphan(loc))
    }

    /// Record which two-phase borrows activated at this location are final.
    fn update_final_two_phases(&mut self, loc: Location) {
        let not_final_places = &mut self.not_final_places;
        for (_, borrowed, is_final) in self
            .data
            .two_phases_activated
            .get_mut(&Orphan(loc))
            .iter_mut()
            .flat_map(|is| is.iter_mut())
        {
            *is_final = NotFinalPlaces::is_final_at(not_final_places, borrowed, loc);
        }
    }

    /// Remember this location if it is a final borrow.
    fn check_final(&mut self, pl: &Place<'tcx>, loc: Location) {
        let is_final = NotFinalPlaces::is_final_at(
            &mut self.not_final_places,
            pl,
            loc.successor_within_block(),
        );
        if let fmir::BorrowKind::Final(deref_pos) = is_final {
            self.data.insert_final_borrow(loc, deref_pos);
        }
    }
}

/// Analysis to run from crates that don't have access to creusot-std.
// TODO: this will be used very soon
#[allow(dead_code)]
pub(crate) fn run_without_specs<'tcx>(
    ctx: &'tcx TranslationCtx<'tcx>,
    def_id: LocalDefId,
) -> BorrowData<'tcx> {
    debug!("run_without_specs for {}", ctx.def_path_str(def_id.to_def_id()));
    let body = callbacks::get_body(ctx.tcx, def_id);
    let mut body_specs = BodySpecs::empty();
    let locals = HashMap::new();
    let analysis_env = AnalysisEnv::new(fmir::ScopeTree::empty(), &locals, None);

    let move_data = MoveData::gather_moves(&body.body, ctx.tcx, |_| true);
    let mut analysis = Analysis::new(ctx, analysis_env, &body, &mut body_specs, &move_data);
    analysis.run();
    analysis.data
}

/// Analysis to run from crates that use creusot-std.
pub(crate) fn run_with_specs<'tcx>(
    ctx: &TranslationCtx<'tcx>,
    body: &BorrowckBody<'tcx>,
    body_specs: &mut BodySpecs<'tcx>,
    body_locals: &BodyLocals<'tcx>,
) -> BorrowData<'tcx> {
    let def_id = body.body.source.def_id();
    debug!("run_with_specs for {}", ctx.tcx.def_path_str(def_id));
    let tcx = ctx.tcx;
    // We take `locals` from `body_specs` and put it back later
    let tree = fmir::ScopeTree::build(&body.body, &body_locals.locals);
    let clos_subst = tcx.is_closure_like(def_id).then(|| {
        let loc = body_locals.vars.get_index(1).unwrap();
        let closure_kind = {
            let TyKind::Closure(_, subst) =
                tcx.type_of(def_id).instantiate_identity().skip_normalization().kind()
            else {
                unreachable!()
            };
            subst.as_closure().kind()
        };
        let self_ = Term::var(*loc.0, loc.1.ty);
        let self_ = match closure_kind {
            ClosureKind::Fn => self_.clone().shr_deref(),
            ClosureKind::FnMut => self_.clone().cur(),
            ClosureKind::FnOnce => self_.clone(),
        };
        ClosSubst::pre_or_cur(tcx, def_id.expect_local(), self_)
    });
    let analysis_env = AnalysisEnv::new(tree, &body_locals.locals, clos_subst);
    let move_data = MoveData::gather_moves(&body.body, tcx, |_| true);
    let mut analysis = Analysis::new(ctx, analysis_env, body, body_specs, &move_data);
    analysis.run();
    analysis.data
}

pub(crate) struct BodyLocals<'tcx> {
    pub(crate) locals: HashMap<Local, Ident>,
    pub(crate) vars: fmir::LocalDecls<'tcx>,
}

impl<'tcx> BodyLocals<'tcx> {
    /// Find a fmir name for each variable in `body`.
    ///
    /// This will skip mir variables that are in `erased_locals`.
    ///
    /// # Returns
    /// - The mapping of mir locals to the symbol used in fmir.
    /// - Each (unique) fmir symbol is then mapped to the [`LocalDecl`] information of the
    ///   mir local (the `vars` variable).
    pub(crate) fn from_body(
        ctx: &TranslationCtx<'tcx>,
        body: &mir::Body<'tcx>,
        erased_locals: &MixedBitSet<Local>,
    ) -> BodyLocals<'tcx> {
        let args = if body.source.promoted.is_some() {
            &[]
        } else {
            &*ctx.sig(body.source.def_id()).inputs
        };

        assert!(body.arg_count == args.len());

        let (vars, locals) = body
            .local_decls
            .iter_enumerated()
            .filter(|(loc, _)| !erased_locals.contains(*loc))
            .map(|(loc, d)| {
                let idx = loc.index();
                let (ident, kind) = if idx == 0 {
                    (Ident::fresh(ctx.crate_name(), "_ret"), LocalKind::Return)
                } else if 0 < idx && idx <= body.arg_count {
                    (
                        args[idx - 1].0.0,
                        LocalKind::Param {
                            open_inv: ctx
                                .params_open_inv(body.source.def_id())
                                .is_some_and(|bs| bs.contains(idx - 1)),
                        },
                    )
                } else if let Some(debug_info) =
                    body.var_debug_info.iter().find(|var_info| match var_info.value {
                        mir::VarDebugInfoContents::Place(p) => {
                            p.as_local().map(|l| l == loc).unwrap_or(false)
                        }
                        _ => false,
                    })
                {
                    let ident = Ident::fresh(
                        ctx.crate_name(),
                        lowercase_prefix("v_", debug_info.name.as_str()),
                    );
                    (ident, LocalKind::User)
                } else {
                    (Ident::fresh(ctx.crate_name(), &format!("_{}", idx)), LocalKind::Temp)
                };
                let ty = ctx.erase_and_anonymize_regions(d.ty);
                ((ident, fmir::LocalDecl { span: d.source_info.span, ty, kind }), (loc, ident))
            })
            .unzip();
        BodyLocals { vars, locals }
    }
}

#[allow(dead_code)]
pub fn debug<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>) {
    let move_data = MoveData::gather_moves(body, tcx, |_| true);

    let mut uninit = MaybeUninitializedPlaces::new(tcx, body, &move_data)
        .iterate_to_fixpoint(tcx, body, None)
        .into_results_cursor(body);

    let mut uninit2 = MaybeUninitializedPlaces::new(tcx, body, &move_data)
        .iterate_to_fixpoint(tcx, body, None)
        .into_results_cursor(body);

    let mut live = MaybeLiveExceptDrop::new(tcx, body, &move_data)
        .iterate_to_fixpoint(tcx, body, None)
        .into_results_cursor(body);

    let mut live2 = MaybeLiveExceptDrop::new(tcx, body, &move_data)
        .iterate_to_fixpoint(tcx, body, None)
        .into_results_cursor(body);

    for (bb, bbd) in traversal::preorder(body) {
        if bbd.is_cleanup {
            continue;
        }
        println!("{:?}", bb);
        let mut loc = bb.start_location();
        for statement in &bbd.statements {
            uninit.seek_before_primary_effect(loc);
            uninit2.seek_after_primary_effect(loc);
            live.seek_before_primary_effect(loc);
            live2.seek_after_primary_effect(loc);

            println!(
                "{:<45} uninit={:?} -> {:?} live={:?} <- {:?}",
                format!("{:?}", statement),
                uninit.get().iter().collect::<Vec<_>>(),
                uninit2.get().iter().collect::<Vec<_>>(),
                live.get().iter().collect::<Vec<_>>(),
                live2.get().iter().collect::<Vec<_>>(),
            );
            loc = loc.successor_within_block();
        }

        uninit.seek_before_primary_effect(loc);
        uninit2.seek_after_primary_effect(loc);
        live.seek_before_primary_effect(loc);
        live2.seek_after_primary_effect(loc);

        println!(
            "{:<45} uninit={:?} -> {:?} live={:?} <- {:?}",
            format!("{:?}", bbd.terminator.kind),
            uninit.get().iter().collect::<Vec<_>>(),
            uninit2.get().iter().collect::<Vec<_>>(),
            live.get().iter().collect::<Vec<_>>(),
            live2.get().iter().collect::<Vec<_>>(),
        );
    }
}

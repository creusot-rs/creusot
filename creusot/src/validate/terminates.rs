//! Detection of loops and mutually recursive functions.
//!
//! Care is taken around the interaction with traits, like the following example:
//! ```ignore
//! pub trait Foo {
//!     #[check(terminates)]
//!     fn foo() {}
//! }
//!
//! impl Foo for i32 {
//!     #[check(terminates)]
//!     fn foo() {
//!         bar::<i32>(); // infinite recursion !
//!     }
//! }
//!
//! #[check(terminates)]
//! pub fn bar<T: Foo>() {
//!     T::foo();
//! }
//! ```
//!
//! The main idea is that `#[check(terminates)]` functions must be ordonnable: if there exists
//! an order, such that no function can refer to a function defined before, then there
//! can be no cycles.
//!
//! # Default function
//!
//! Default function in traits, as well as `impl` blocks marked with `default`, are
//! special-cased when handling logical functions: see the documentation in
//! [`ImplDefaultTransparent`] for more details.
//!
//! Some default functions are checked in the trait instead: see [`is_checked_in_trait`].
// FIXME:
// There are still cycles that are not detected in logic function, because of builtins.
// For example, calling `inv(x)` does not add an arc going to `x.invariant()`.
// The same happens for (at least) `resolve`, `precondition`, `postcondition`.

use crate::{
    backend::is_trusted_item,
    contracts_items::{
        has_variant_clause, is_logic, is_loop_variant, is_no_translate, is_pearlite, is_sealed,
        is_trusted_ghost, is_trusted_terminates,
    },
    ctx::{HasTyCtxt as _, Opacity, TranslationCtx},
    resolution::{ImplSelection, ImplSource_, TraitResolved, select_trait_impl},
    translation::pearlite::{
        Ident, Literal, Pattern, Term, TermKind,
        visit::{TermVisitor, super_visit_term},
    },
    util::{caller_bounds, erased_identity_for_item},
};
use indexmap::{IndexMap, IndexSet};
use petgraph::{algo::tarjan_scc, graph};
use rustc_hir::{
    def::DefKind,
    def_id::{CRATE_DEF_ID, DefId, LocalDefId},
};
use rustc_index::bit_set::DenseBitSet;
use rustc_infer::{infer::TyCtxtInferExt as _, traits::ImplSource};
use rustc_middle::{
    thir::{self, visit::Visitor},
    ty::{
        self, ClauseKind, EarlyBinder, FnDef, GenericArgs, ParamEnv, PredicateKind, TraitRef,
        TyCtxt, TyKind, TypingEnv, TypingMode,
    },
};
use rustc_span::Span;
use rustc_trait_selection::traits::{
    normalize_param_env_or_error, specialization_graph, translate_args,
};
use rustc_type_ir::Binder;
use std::collections::{HashMap, HashSet};

pub(crate) type RecursiveCalls = IndexMap<DefId, IndexSet<DefId>>;

/// Validate that a `#[check(terminates)]` function cannot loop indefinitely. This includes:
/// - forbidding program function from using loops without a variant.
/// - forbidding (mutual) recursive calls, especially when traits are involved.
///
/// Note that for logical functions, these are relaxed: we don't check loops, nor simple
/// recursion, because why3 will handle it for us.
///
/// # Returns
///
/// For each function with a `#[variant]`, returns the called function before
/// which the variant should have decreased.
#[must_use]
pub(crate) fn validate_terminates(ctx: &TranslationCtx) -> RecursiveCalls {
    debug!("Validating termination...");
    // Check for ghost loops
    for local_id in ctx.hir_body_owners() {
        let def_id = local_id.to_def_id();
        if is_no_translate(ctx.tcx, def_id)
            || !is_logic(ctx.tcx, def_id) && is_trusted_item(ctx.tcx, def_id)
            || is_trusted_terminates(ctx.tcx, def_id)
        {
            continue;
        }
        let (thir, expr) = ctx.thir_body(local_id);
        let thir = &thir.borrow();
        let mut visitor = GhostLoops { thir, ctx, is_in_ghost: false };
        visitor.visit_expr(&thir[expr]);
    }

    let CallGraph { graph: mut call_graph } = CallGraph::build(ctx);

    let mut recursive_calls = RecursiveCalls::new();

    // Detect simple recursion
    for fun_index in call_graph.node_indices() {
        let node = call_graph.node_weight(fun_index).unwrap();
        let def_id = node.def_id();
        let Some(self_edge) = call_graph.find_edge(fun_index, fun_index) else {
            continue;
        };
        assert!(node.is_local_or_specialized());
        let span = match call_graph.remove_edge(self_edge).unwrap() {
            DepKind::Call(span) => span,
            DepKind::NonCall(span) => {
                let mut err = ctx.error(
                    ctx.def_span(def_id),
                    "Recursive function occurrence which is not a function call",
                );
                err.span_note(span, "Recursive occurrence");
                err.emit();
                continue;
            }
            _ => unreachable!(),
        };
        let pearlite = is_pearlite(ctx.tcx, def_id);
        if !pearlite && !ctx.sig(def_id).contract.purity.is_terminates() {
            // We don't care about termination
            continue;
        }
        if has_variant_clause(ctx.tcx, def_id) {
            recursive_calls.entry(def_id).or_default().insert(def_id);
            continue;
        }
        if pearlite && is_structurally_recursive(ctx, def_id) {
            // Termination is guaranteed, we can forget that this function is recursive.
            continue;
        }
        let fun_span = ctx.def_span(def_id);
        let msg = if pearlite {
            "Recursive logic function without a `#[variant]` clause or a structurally decreasing argument"
        } else {
            "Recursive program function without a `#[variant]` clause"
        };
        let mut error = ctx.error(fun_span, msg);
        error.span_note(span, "Recursive call happens here");
        error.emit();
    }

    // detect mutual recursion
    let cycles = tarjan_scc(&call_graph);
    for cycle in cycles {
        // FIXME: if there is a variant on all the functions in the cycle, then
        // - Check that the type of the variant is the same! (not trivial, what about substitutions ?)
        // - Insert the recursive call in `recursive_calls`
        // - do not report an error here :)

        // find a root as a function which is local, or specialized for a local impl
        let Some(root_idx) = cycle.iter().position(|n| {
            let node = call_graph.node_weight(*n).unwrap();
            node.is_local_or_specialized() && ctx.def_kind(node.def_id()).is_fn_like()
        }) else {
            continue;
        };
        let root = cycle[root_idx];

        if cycle.len() == 1 && call_graph.edges_connecting(root, root).count() == 0 {
            // Need more than 2 components.
            continue;
        }
        let in_cycle: HashSet<_> = cycle.into_iter().collect();
        let cycle = find_path(&call_graph, &in_cycle, root, root);
        let root_def_id = call_graph[root].def_id();
        let mut error = ctx.error(
            ctx.def_span(root_def_id),
            format!(
                "Mutually recursive functions: when calling `{}`...",
                ctx.def_path_str(root_def_id)
            ),
        );
        let mut next_node = root;
        let mut current_node;
        for (index, &node) in cycle.iter().enumerate() {
            current_node = next_node;
            next_node = node;
            let last = index == cycle.len() - 1;
            let Some(e) = call_graph.find_edge(current_node, next_node) else {
                continue;
            };
            let call = call_graph[e];
            let adverb = if index == 0 {
                ""
            } else if last && cycle.len() > 1 {
                "finally "
            } else {
                "then "
            };
            let punct = if last { "." } else { "..." };
            let f1 = ctx.def_path_str(call_graph[current_node].def_id());
            let next_node = call_graph[next_node].def_id();
            let f2 = ctx.def_path_str(next_node);

            use DepKind::*;
            match call {
                Call(span) => {
                    error.span_note(span, format!("{adverb}`{f1}` calls `{f2}`{punct}"));
                }
                NonCall(span) => {
                    error.span_note(span, format!("{adverb}`{f1}` uses `{f2}`{punct}"));
                }
                GenericBound(indirect_id, span) => {
                    let f3 = ctx.def_path_str(indirect_id);
                    error.span_note(
                        span,
                        format!(
                            "{adverb}`{f1}` uses the impl `{f2}` via the call to `{f3}`{punct}"
                        ),
                    );
                }
                ImplMember => {
                    error.span_note(
                        ctx.def_span(next_node),
                        format!("{adverb}the method `{f2}` might be called"),
                    );
                }
            }
        }
        error.emit();
    }
    ctx.dcx().abort_if_errors();
    recursive_calls
}

struct CallGraph {
    graph: graph::DiGraph<GraphNode, DepKind>,
}

#[derive(Default)]
struct BuildFunctionsGraph<'tcx> {
    graph: graph::DiGraph<GraphNode, DepKind>,
    graph_node_to_index: IndexMap<GraphNode, graph::NodeIndex>,
    /// Stores the generic bounds that are left when instantiating the default method in
    /// the impl block.
    ///
    /// This is used to retrieve all the bounds when calling this function.
    default_functions_bounds: IndexMap<graph::NodeIndex, Vec<ty::Clause<'tcx>>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct GraphNode {
    def_id: DefId,
    kind: GraphNodeKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum GraphNodeKind {
    /// A normal function.
    Function,
    /// This node is used in the following case:
    /// ```
    /// # macro_rules! ignore { ($($t:tt)*) => {}; }
    /// # ignore! {
    /// trait Tr { // possibly in another crate
    ///     #[logic(open)] fn f() { /* ... */ }
    /// }
    /// impl Tr for Ty {} // in the current crate
    /// # }
    /// ```
    /// In this case, we create an additional node in the graph, corresponding to the
    /// instantiation of the default function for this impl block.
    ///
    /// # Why though?
    ///
    /// First, this is sound, because it acts as if the function was actually written in
    /// the impl block (with the same definition as the default one).
    ///
    /// Then we feel this is justified to do this transformation, precisely because the
    /// default function is transparent at the point of the impl, so the user can 'see'
    /// its definition.
    ///
    /// The `def_id` in the `GraphNode` will be the default implementation selected for the impl block.
    ImplDefaultTransparent {
        impl_id: LocalDefId,
    },
    Impl,
}

impl GraphNode {
    fn def_id(&self) -> DefId {
        self.def_id
    }

    /// The definition is in the current crate, or it is specialized for an impl of the current crate.
    fn is_local_or_specialized(&self) -> bool {
        self.def_id.is_local() || matches!(self.kind, GraphNodeKind::ImplDefaultTransparent { .. })
    }

    fn function(def_id: DefId) -> Self {
        Self { def_id, kind: GraphNodeKind::Function }
    }

    fn impl_default(def_id: DefId, impl_id: LocalDefId) -> Self {
        Self { def_id, kind: GraphNodeKind::ImplDefaultTransparent { impl_id: impl_id } }
    }

    fn impl_(def_id: DefId) -> Self {
        Self { def_id, kind: GraphNodeKind::Impl }
    }
}

#[derive(Clone, Copy, Debug)]
enum DepKind {
    /// Call of a function.
    Call(Span),
    /// Occurrence of a function that's not a call.
    ///
    /// Cycles involving `NonCall` are never allowed since they lose track of the variant.
    NonCall(Span),
    /// 'Indirect' call, this is an egde going inside an `impl` block. This happens when
    /// calling a generic function while specializing a type. For example:
    /// ```rust
    /// fn f<T: Clone>() { /* ... */ }
    /// fn g() { f::<i32>(); } // arc from g to `i32::clone`
    /// ```
    ///
    /// The `DefId` is the one for the generic function, here `f`.
    GenericBound(DefId, Span),
    /// Edge from an impl block to its member
    ImplMember,
}

impl<'tcx> BuildFunctionsGraph<'tcx> {
    /// Insert a new node in the graph, or fetch an existing node id.
    fn insert_node(&mut self, graph_node: GraphNode) -> graph::NodeIndex {
        *self
            .graph_node_to_index
            .entry(graph_node)
            .or_insert_with(|| self.graph.add_node(graph_node))
    }

    /// Process the dependency from `node` to `fun_id`.
    ///
    /// If `node` is a default function in `trait Tr`, then `self_bound` is `Self: Tr`.
    fn function_dep(
        &mut self,
        ctx: &TranslationCtx<'tcx>,
        node: graph::NodeIndex,
        typing_env: TypingEnv<'tcx>,
        self_bound: Option<TraitRef<'tcx>>,
        mut fun_id: DefId,
        mut subst: GenericArgs<'tcx>,
        span: Span,
        is_call: bool,
    ) {
        // WARNING: `subst`` is not normalized (but we don't seem to use the fact that it should be)
        let res = TraitResolved::resolve_item(ctx.tcx, typing_env, fun_id, subst);
        if let TraitResolved::Instance { def, .. } = res {
            (fun_id, subst) = def;
        }

        let caller_id = self.graph[node].def_id;
        let called_node: Option<graph::NodeIndex>;
        // FIXME don't compute this if unneeded
        let mut bounds: Vec<ty::Clause<'tcx>> = EarlyBinder::bind(
            ctx.tcx,
            caller_bounds(ctx.tcx, ctx.param_env(fun_id)).collect::<Vec<_>>(),
        )
        .instantiate(ctx.tcx, subst)
        .skip_normalization();
        match res {
            TraitResolved::Instance { impl_: ImplSource_::Impl(impl_defid, impl_args), .. }
                if let Some(impl_ldid) = impl_defid.as_local() // The impl is local
                    && has_specialized_default(ctx, impl_ldid, fun_id) =>
            {
                let (node, bnds) = self.visit_specialized_default_function(ctx, impl_ldid, fun_id);
                called_node = Some(node);
                bounds = EarlyBinder::bind(ctx.tcx, bnds.clone())
                    .instantiate(ctx.tcx, subst.rebase_onto(ctx.tcx, ctx.parent(fun_id), impl_args))
                    .skip_normalization();
            }
            // `Self::fun_id()` in a default function: this may call the default definition of `fun_id`.
            TraitResolved::UnknownFound
            | TraitResolved::Instance { impl_: ImplSource_::Param, .. } // `fun_id` is sealed
                if let Some(self_bound) = self_bound
                    && ctx.trait_of_assoc(fun_id) == Some(self_bound.def_id) =>
            {
                let trait_ref = TraitRef::from_assoc(ctx.tcx, self_bound.def_id, subst);
                if trait_ref != self_bound {
                    // This should never happen in correct programs: the bound `trait_ref` would fail
                    // the recursive trait check (we do not support specialization).
                    ctx.dcx().span_delayed_bug(
                        span,
                        format!("unexpected trait `{trait_ref:?}`, instead of `{self_bound:?}`"),
                    );
                }
                // We need an edge to the default definition of `fun_id` if:
                // - it is checked in the trait, since the impls do not check it again, or
                // - it is sealed, since this is always the definition that is called, or
                // - this is a self-call: we need the self-loop to check the variant.
                if is_checked_in_trait(ctx, fun_id)
                    || is_sealed(ctx.tcx, fun_id)
                    || fun_id == caller_id
                {
                    called_node = Some(self.insert_node(GraphNode::function(fun_id)));
                } else {
                    // The impls see the definition of `fun_id`, or `fun_id` is allowed to loop
                    called_node = None;
                }
                // `Self: Tr` is only used to select `fun_id`
                bounds.retain(|bound| {
                    bound.as_trait_clause().map(|b| b.skip_binder().trait_ref) != Some(self_bound)
                });
            }
            TraitResolved::Instance { .. } | TraitResolved::NotATraitItem => {
                called_node = Some(self.insert_node(GraphNode::function(fun_id)))
            }
            TraitResolved::UnknownFound => called_node = None,
            TraitResolved::BuiltinFn | TraitResolved::BuiltinClone | TraitResolved::BuiltinDyn => {
                called_node = None;
                let trait_ref =
                    TraitRef::from_assoc(ctx.tcx, ctx.trait_of_assoc(fun_id).unwrap(), subst);
                let clause = ctx
                    .tcx
                    .mk_predicate(Binder::dummy(PredicateKind::Clause(ClauseKind::Trait(
                        ty::TraitClause { trait_ref, polarity: ty::ClausePolarity::Positive },
                    ))))
                    .expect_clause();
                bounds = vec![clause];
            }
            TraitResolved::NoInstance(_) => unreachable!(),
        }

        if let Some(called_node) = called_node {
            let kind = if is_call { DepKind::Call(span) } else { DepKind::NonCall(span) };
            self.update_edge(node, called_node, kind);
        }
        let forbidden_bound = if is_checked_in_trait(ctx, caller_id) { self_bound } else { None };
        let mut uses_forbidden_bound = false;
        let impls = proof_tree_nodes(ctx.tcx, typing_env, bounds, |hypothesis| {
            if Some(hypothesis) == forbidden_bound {
                uses_forbidden_bound = true;
            } else if let Some(TraitRef { def_id, .. }) = forbidden_bound
                && def_id == hypothesis.def_id
            {
                // This should never happen in correct programs: the definition of the trait
                // cannot mention itself, because it would fail the recursive trait check.
                ctx.dcx().span_delayed_bug(
                    span,
                    format!("unexpected hypothesis `{hypothesis:?}`, instead of `{self_bound:?}`"),
                );
            }
        });
        for impl_id in impls {
            let item_node = self.insert_node(GraphNode::impl_(impl_id));
            self.graph.update_edge(node, item_node, DepKind::GenericBound(fun_id, span));
        }
        if uses_forbidden_bound {
            let caller = ctx.def_path_str(caller_id);
            let callee = ctx.def_path_str(fun_id);
            let trait_ = ctx.def_path_str(self_bound.unwrap().def_id);
            ctx.error(
                span,
                format!("The default function `{caller}` cannot use `Self: {trait_}` to call `{callee}`"),
            )
            .with_note(format!(
                "`{callee}` might call `{caller}`, and the impls of `{trait_}` cannot detect this recursion"
            ))
            .emit();
        }
    }

    /// If an edge exists, only overwrite from `CallKind::Direct` to `NonCall`.
    fn update_edge(&mut self, a: graph::NodeIndex, b: graph::NodeIndex, e: DepKind) {
        if let Some(ix) = self.graph.find_edge(a, b)
            && let Some(ed) = self.graph.edge_weight_mut(ix)
        {
            if let DepKind::Call(_) = *ed
                && let DepKind::NonCall(_) = e
            {
                *ed = e;
            }
            return;
        }
        self.graph.add_edge(a, b, e);
    }

    /// This visits the special function that is called when calling:
    /// - a default function in a trait (or in a default impl)
    /// - that is logical
    /// - and visible at the point of implementation, that is
    ///   ```ignore
    ///   trait Tr {
    ///       #[logic] fn f() {}
    ///   }
    ///   impl Tr for i32 { }
    ///   #[logic] fn g() { <i32 as Tr>::f(); }
    ///   ```
    ///   Here the implementation `<i32 as Tr>` generates an additional node in the
    ///   termination graph, which is "`f` but specialized in `impl Tr for i32`".
    ///
    /// This should only be called if [`has_specialized_default`] holds.
    ///
    /// # Returns
    ///
    /// The index of the specialized node in the graph, and the bounds that should hold when calling it.
    fn visit_specialized_default_function(
        &mut self,
        ctx: &TranslationCtx<'tcx>,
        impl_id: LocalDefId,
        item_id: DefId,
    ) -> (graph::NodeIndex, &Vec<ty::Clause<'tcx>>) {
        let node = self.insert_node(GraphNode::impl_default(item_id, impl_id));
        if let Some(bounds) = self.default_functions_bounds.get(&node) {
            return (node, bounds);
        }

        let trait_id = ctx.impl_trait_id(impl_id.to_def_id());

        let spec_node_def = if let Some(def_impl) = ctx.impl_of_assoc(item_id) {
            specialization_graph::Node::Impl(def_impl)
        } else {
            specialization_graph::Node::Trait(trait_id)
        };

        // translate the args of the impl to match the trait.
        let infcx = ctx.infer_ctxt().build(TypingMode::non_body_analysis());
        let impl_param_env = ctx.param_env(impl_id.into());
        let impl_args = erased_identity_for_item(ctx.tcx, impl_id.into());
        let impl_args =
            translate_args(&infcx, impl_param_env, impl_id.into(), impl_args, spec_node_def);

        // Take the generic arguments of the default function, instantiated with
        // the type parameters from the impl block.
        let func_impl_args = erased_identity_for_item(ctx.tcx, item_id);
        let func_impl_args = func_impl_args.rebase_onto(ctx.tcx, spec_node_def.def_id(), impl_args);

        let item_bounds = caller_bounds(ctx.tcx, ctx.param_env(item_id));
        let defimpl_bounds =
            caller_bounds(ctx.tcx, ctx.param_env(spec_node_def.def_id())).collect::<HashSet<_>>();
        // Before instantiating the bounds, keep only those that are not inherited from the defining
        // impl. After instantiation, they will be implied by the bounds of the inheriting
        // impl.
        let typing_env_for_bounds = TypingEnv::new(impl_param_env, TypingMode::non_body_analysis());
        let bounds = caller_bounds(ctx.tcx, impl_param_env).chain(item_bounds.filter_map(|b| {
            if defimpl_bounds.contains(&b) {
                return None;
            }
            if let Ok(res) = ctx.tcx.try_normalize_erasing_regions(
                typing_env_for_bounds,
                EarlyBinder::bind(ctx.tcx, b).instantiate(ctx.tcx, func_impl_args),
            ) {
                Some(res)
            } else {
                ctx.dcx().delayed_bug("failed to normalize bounds");
                None
            }
        }));

        // data for when we call this function
        let param_env = ParamEnv::new(ctx.tcx, ctx.mk_clauses_from_iter(bounds));
        let typing_env = ctx.typing_env_with(item_id, param_env);

        let bounds = caller_bounds(ctx.tcx, param_env).collect();
        self.default_functions_bounds.insert(node, bounds);

        let mut visitor = TermCalls { results: IndexSet::new() };
        let term = ctx.logic_term(item_id).unwrap();
        visitor.visit_term(term);
        for (called_id, generic_args, call_span) in visitor.results {
            // Instantiate the args for the call with the context we just built up.
            let actual_args = EarlyBinder::bind(ctx.tcx, generic_args)
                .instantiate(ctx.tcx, func_impl_args)
                .skip_normalization();
            self.function_dep(ctx, node, typing_env, None, called_id, actual_args, call_span, true);
        }
        (node, &self.default_functions_bounds[&node])
    }
}

/// Whether the method `item_id`, used by the impl `impl_id`, should be represented by a specialized node
/// (see [`GraphNodeKind::ImplDefaultTransparent`]).
fn has_specialized_default(ctx: &TranslationCtx, impl_id: LocalDefId, item_id: DefId) -> bool {
    // The method is defined in an ancestor of the impl
    ctx.impl_of_assoc(item_id) != Some(impl_id.to_def_id())
        // The method is logic
        && is_pearlite(ctx.tcx, item_id)
        && ctx.is_transparent_from(item_id, impl_id.to_def_id())
}

/// There are two modes to handle the traversal of default method definitions:
///
/// - Either this is an open logic definition, in which case we specialize this definition of the
///   method at every impl, and the generic definition of the method can be (almost) ignored.
///
///   We ACTUALLY don't ignore it, because this default method can be recursive, and we need to
///   detect this recursion, in order to make sure that we check its variant. So we do also traverse
///   the default method definition, but in a context where we allow uses of the constraint
///   `Self: Trait`, and no edge will point to this method, unless it is sealed (edges point to the
///   specialized versions). Hence, the only relevant edges added by this traversal are self-loops
///   and edges to sealed methods: this is the recursion that does not depend on the impl.
///
/// - Otherwise, we cannot be sure that all the impls will be able to use the specialized traversal.
///   We switch to a different mode, where we consider that the default method is defined before the
///   trait, so that the constraint `Self: Trait` is not available, except for directly calling
///   another method `Self::x()`. The impls that do not redefine the default method point to its
///   definition. Anything else that calls the default method has to have the full bound
///   `Self: Trait`. In particular, any call from the methods of these impls creates a loop.
///
/// This function returns `true` for the second mode.
fn is_checked_in_trait(ctx: &TranslationCtx, item_id: DefId) -> bool {
    let Some(trait_id) = ctx.trait_of_assoc(item_id) else { return false };
    if !ctx.defaultness(item_id).has_value() {
        return false;
    }
    if !is_pearlite(ctx.tcx, item_id) {
        return ctx.sig(item_id).contract.purity.is_terminates();
    }
    match *ctx.opacity(item_id) {
        Opacity::Opaque => true,
        // All the impls see the definition if it is visible wherever the trait is.
        Opacity::Transparent(vis) => {
            vis.partial_cmp(ctx.visibility(trait_id), ctx.tcx).is_none_or(|ord| ord.is_lt())
        }
    }
}

impl CallGraph {
    /// Build the call graph of all functions appearing in the current crate,
    /// exclusively for the purpose of termination checking.
    ///
    /// In particular, this means it only contains `#[check(terminates)]` or `#[trusted(terminates)]` functions.
    fn build(ctx: &TranslationCtx) -> Self {
        let tcx = ctx.tcx;
        let mut build_call_graph = BuildFunctionsGraph::default();

        for local_id in ctx.hir_body_owners() {
            let def_id = local_id.to_def_id();

            if is_no_translate(ctx.tcx, def_id)
                || !is_logic(ctx.tcx, def_id) && is_trusted_item(ctx.tcx, def_id)
                || is_trusted_ghost(ctx.tcx, def_id)
                || is_trusted_terminates(ctx.tcx, def_id)
            {
                continue;
            }
            trace!("entering {}", ctx.def_path_str(def_id));

            let contract = &ctx.sig(def_id).contract;
            let terminates = contract.purity.is_terminates();
            if let Some(variant) = &contract.variant
                && !is_pearlite(ctx.tcx, def_id)
                && !terminates
            {
                ctx.dcx().struct_span_warn(variant.span, "variant will be ignored")
                    .with_span_note(ctx.def_span(def_id), "This function is not a logical function, and is not marked with `#[terminates]`.")
                    .emit();
            }
            let node = build_call_graph.insert_node(GraphNode::function(def_id));

            // For termination checking of trait impl members, `typing_env` should be the one from the trait definition.
            // This prevents smuggling recursive constraints within redundant trait bounds.
            let typing_env = if let Some(trait_item_id) = tcx.trait_item_of(def_id) {
                ctx.typing_env_with(def_id, param_env_for_termination(tcx, trait_item_id, def_id))
            } else {
                ctx.typing_env(def_id)
            };
            let (thir, expr) = ctx.thir_body(local_id);
            let thir = &thir.borrow();

            // Collect functions called by this function
            let deps = &mut vec![];
            FunctionDeps { def_id, thir, ctx, terminates, deps }.visit_expr(&thir[expr]);

            let self_bound = tcx.trait_of_assoc(def_id).map(|trait_id| {
                let args = erased_identity_for_item(tcx, trait_id);
                TraitRef::new_from_args(tcx, trait_id, args)
            });
            for &(fun_id, args, span, is_call) in deps.iter() {
                build_call_graph
                    .function_dep(ctx, node, typing_env, self_bound, fun_id, args, span, is_call);
            }
        }

        // Add an edge from every trait impl to its methods.
        for (&trait_id, impls) in tcx.all_local_trait_impls(()) {
            let trait_def = tcx.trait_def(trait_id);
            for &impl_id in impls {
                let ancestors = trait_def.ancestors(tcx, impl_id.to_def_id()).unwrap();
                for &item in tcx.associated_item_def_ids(trait_id) {
                    if let DefKind::AssocFn = tcx.def_kind(item) {
                        let leaf_def = ancestors.leaf_def(tcx, item).unwrap();
                        let impl_node =
                            build_call_graph.insert_node(GraphNode::impl_(impl_id.to_def_id()));
                        let leaf_id = leaf_def.item.def_id;
                        let item_node = if leaf_def.item.defaultness(tcx).has_value()
                            && has_specialized_default(ctx, impl_id, leaf_id)
                        {
                            // The body of the default method may use the impl.
                            build_call_graph
                                .visit_specialized_default_function(ctx, impl_id, leaf_id)
                                .0
                        } else {
                            build_call_graph.insert_node(GraphNode::function(leaf_id))
                        };
                        build_call_graph.graph.update_edge(
                            impl_node,
                            item_node,
                            DepKind::ImplMember,
                        );
                    }
                }
            }
        }

        Self { graph: build_call_graph.graph }
    }
}

/// Gather the functions that occur in a particular function, and store them in `deps`.
///
/// This will also flag loops without variants in `#[check(terminates)]` functions.
struct FunctionDeps<'a, 'tcx> {
    def_id: DefId,
    thir: &'a thir::Thir<'tcx>,
    ctx: &'a TranslationCtx<'tcx>,
    terminates: bool,
    /// Contains:
    /// - The id of the function.
    /// - The generic args for this call.
    /// - The span of the call (for error messages).
    /// - Whether the occurrence is a function call.
    deps: &'a mut Vec<(DefId, GenericArgs<'tcx>, Span, bool)>,
}

impl<'a, 'tcx> Visitor<'a, 'tcx> for FunctionDeps<'a, 'tcx> {
    fn thir(&self) -> &'a thir::Thir<'tcx> {
        self.thir
    }

    fn visit_expr(&mut self, expr: &'a thir::Expr<'tcx>) {
        use thir::ExprKind::*;
        match expr.kind {
            ZstLiteral { .. } if let &FnDef(def_id, generic_args) = expr.ty.kind() => {
                self.deps.push((def_id, generic_args.no_bound_vars().unwrap(), expr.span, false));
            }
            Call { ty, fun, ref args, .. }
                if let fun = &self.thir[fun]
                    && self.is_trivial_fun(fun)
                    && let &FnDef(def_id, generic_args) = ty.kind() =>
            {
                self.deps.push((def_id, generic_args.no_bound_vars().unwrap(), fun.span, true));
                for &arg in &**args {
                    self.visit_expr(&self.thir()[arg]);
                }
                // Don't visit `fun` recursively, to avoid flagging it as a non-call
                return;
            }
            Closure(thir::ClosureExpr { closure_id, .. }) => {
                let (thir, expr) = self.ctx.thir_body(closure_id);
                let thir = &thir.borrow();
                FunctionDeps { thir, deps: self.deps, ..*self }.visit_expr(&thir[expr]);
            }
            Loop { body } if self.terminates => {
                let body = &self.thir.exprs[body];
                let block = match body.kind {
                    thir::ExprKind::Block { block } => block,
                    _ => unreachable!(),
                };
                let has_variant = if let Some(&s) = self.thir.blocks[block].stmts.first() {
                    let s = &self.thir.stmts[s];
                    match &s.kind {
                        thir::StmtKind::Expr { .. } => false,
                        thir::StmtKind::Let { pattern, .. } => {
                            matches!(pattern.ty.kind(), rustc_type_ir::TyKind::Closure(clos_id, _) if is_loop_variant(self.ctx.tcx, *clos_id))
                        }
                    }
                } else {
                    false
                };
                if !has_variant {
                    let fun_span = self.ctx.tcx.def_span(self.def_id);
                    let suggestion_span = expr.span.shrink_to_lo();
                    self.ctx
                        .error(
                            fun_span,
                            "`#[check(terminates)]` function must not contain loops without variants.",
                        )
                        .with_span_note(expr.span, "looping occurs here")
                        .with_span_suggestion(
                            suggestion_span,
                            "Add a variant here",
                            "#[variant(...)]",
                            rustc_errors::Applicability::HasPlaceholders,
                        )
                        .emit();
                }
            }
            NamedConst { def_id, args, .. } => {
                self.deps.push((def_id, args, expr.span, true));
            }
            _ => {}
        }
        thir::visit::walk_expr(self, expr);
    }
}

impl<'tcx> FunctionDeps<'_, 'tcx> {
    /// Is a function name
    fn is_trivial_fun(&self, fun: &thir::Expr<'tcx>) -> bool {
        use thir::ExprKind::*;
        match fun.kind {
            Scope { value, .. } => self.is_trivial_fun(&self.thir[value]),
            ZstLiteral { .. } => true,
            _ => false,
        }
    }
}

/// Gather the loops in `ghost!` code for a given function.
struct GhostLoops<'thir, 'tcx> {
    thir: &'thir thir::Thir<'tcx>,
    ctx: &'thir TranslationCtx<'tcx>,
    is_in_ghost: bool,
}

impl<'thir, 'tcx> Visitor<'thir, 'tcx> for GhostLoops<'thir, 'tcx> {
    fn thir(&self) -> &'thir thir::Thir<'tcx> {
        self.thir
    }

    fn visit_expr(&mut self, expr: &'thir thir::Expr<'tcx>) {
        match expr.kind {
            thir::ExprKind::Closure(thir::ClosureExpr { closure_id, .. }) => {
                let (thir, expr) = self.ctx.thir_body(closure_id);
                let thir = &thir.borrow();
                GhostLoops { thir, ..*self }.visit_expr(&thir[expr]);
            }
            thir::ExprKind::Loop { body } if self.is_in_ghost => {
                let body = &self.thir.exprs[body];
                let block = match body.kind {
                    thir::ExprKind::Block { block } => block,
                    _ => unreachable!(),
                };
                let has_variant = if let Some(&s) = self.thir.blocks[block].stmts.first() {
                    let s = &self.thir.stmts[s];
                    match &s.kind {
                        thir::StmtKind::Expr { .. } => false,
                        thir::StmtKind::Let { pattern, .. } => {
                            matches!(pattern.ty.kind(), rustc_type_ir::TyKind::Closure(clos_id, _) if is_loop_variant(self.ctx.tcx, *clos_id))
                        }
                    }
                } else {
                    false
                };
                if !has_variant {
                    self.ctx
                        .error(
                            expr.span,
                            "`ghost!` blocks must not contain loops without variants.",
                        )
                        .with_span_suggestion(
                            expr.span.shrink_to_lo(),
                            "add a variant here",
                            "#[variant(...)]",
                            rustc_errors::Applicability::HasPlaceholders,
                        )
                        .emit();
                }
            }
            thir::ExprKind::Scope { hir_id, .. } => {
                if super::is_ghost_block(self.ctx.tcx, hir_id) {
                    let old_is_ghost = std::mem::replace(&mut self.is_in_ghost, true);
                    thir::visit::walk_expr(self, expr);
                    self.is_in_ghost = old_is_ghost;
                    return;
                }
            }
            _ => {}
        }
        thir::visit::walk_expr(self, expr);
    }
}

struct TermCalls<'tcx> {
    results: IndexSet<(DefId, GenericArgs<'tcx>, Span)>,
}

impl<'tcx> TermVisitor<'tcx> for TermCalls<'tcx> {
    fn visit_term(&mut self, term: &Term<'tcx>) {
        super_visit_term(term, self);
        match term.kind {
            TermKind::Call { id, subst, args: _ } => {
                self.results.insert((id, subst, term.span));
            }
            TermKind::Lit(Literal::ZST) if let &TyKind::FnDef(id, subst) = term.ty.kind() => {
                self.results.insert((id, subst.no_bound_vars().unwrap(), term.span));
            }
            _ => (),
        }
    }
}

/// Verifies whether a given term is structurally recursive: that is, each
/// recursive call is made to a component of an argument to the prior call.
///
/// The check must also ensure that we are always recursing on the *same*
/// argument since otherwise we could 'ping pong' infinitely.
///
/// This check can be extended in the future
fn is_structurally_recursive<'tcx>(ctx: &TranslationCtx<'tcx>, self_id: DefId) -> bool {
    struct StructuralRecursion<'a> {
        /// A tuple `(v, (root, strictly))` in this map means that
        /// `v` is smaller than `root` (or `strictly` smaller)
        smaller_than: HashMap<Ident, (Ident, bool)>,
        self_id: DefId,
        /// Candidate decreasing arguments
        decreasing_args: DenseBitSet<usize>,
        args: &'a [Ident],
    }

    impl StructuralRecursion<'_> {
        fn valid(&self) -> bool {
            !self.decreasing_args.is_empty()
        }

        /// `t` is strictly smaller than `arg`
        fn is_smaller_than(&self, t: &Term, arg: Ident) -> bool {
            self.root(t) == Some((arg, true))
        }

        /// Find argument that `t` is smaller than, if any
        fn root(&self, t: &Term) -> Option<(Ident, bool)> {
            let (var, strictly) = local_root(t)?;
            let &(nm, strictly2) = self.smaller_than.get(&var)?;
            Some((nm, strictly || strictly2))
        }

        /// Record that the variables in `pat` are smaller (possibly `strictly`) than the root, if any
        fn bind_smaller(&mut self, root: Ident, strictly: bool, pat: &Pattern) {
            let mut binds = Vec::new();
            pat.binds_smaller(false, &mut binds);
            binds.into_iter().for_each(|(b, strictly2)| {
                self.smaller_than.insert(b, (root, strictly || strictly2));
            })
        }
    }

    /// Return a variable `v` such that the value of `t` is a substructure of `v`,
    /// and `true` if it is a strictly smaller substructure.
    fn local_root(mut t: &Term) -> Option<(Ident, bool)> {
        let mut strictly = false;
        loop {
            match &t.kind {
                TermKind::Var(var) => return Some((var.0, strictly)),
                TermKind::Coerce { arg } => {
                    t = arg;
                    continue;
                }
                TermKind::Projection { lhs, .. } => {
                    t = lhs;
                    strictly = true;
                    continue;
                }
                _ => return None,
            }
        }
    }

    impl TermVisitor<'_> for StructuralRecursion<'_> {
        fn visit_term(&mut self, term: &Term<'_>) {
            match &term.kind {
                TermKind::Call { id, args, .. } if *id == self.self_id => {
                    for (i, (arg, nm)) in args.iter().zip(self.args.iter()).enumerate() {
                        if !self.is_smaller_than(arg, *nm) {
                            self.decreasing_args.remove(i);
                        }
                    }
                }
                // Recall that binders in `Term` are already unique, so we can just process all the binders
                // ahead of time, without deleting unbound variables when descending in different subterms.
                TermKind::Let { pattern, arg, .. } => {
                    if let Some((root, strictly)) = self.root(arg) {
                        self.bind_smaller(root, strictly, pattern);
                    }
                }
                TermKind::Match { arms, scrutinee } => {
                    if let Some((root, strictly)) = self.root(scrutinee) {
                        for (pat, _) in arms {
                            self.bind_smaller(root, strictly, pat);
                        }
                    }
                }
                _ => {}
            }
            super_visit_term(term, self)
        }
    }

    let term = ctx.logic_term(self_id).unwrap();

    let args: &[Ident] = &ctx
        .inputs_and_output(self_id)
        .0
        .iter()
        .map(|(ident, _, _)| ident.0)
        .collect::<Box<[Ident]>>();

    let mut s = StructuralRecursion {
        self_id,
        smaller_than: args.iter().map(|&ident| (ident, (ident, false))).collect(),
        decreasing_args: DenseBitSet::new_filled(args.len()),
        args,
    };

    s.visit_term(term);

    s.valid()
}

fn trait_refs_of_clauses<'tcx>(
    tcx: TyCtxt<'tcx>,
    clauses: impl IntoIterator<Item = ty::Clause<'tcx>>,
) -> impl Iterator<Item = ty::TraitRef<'tcx>> {
    clauses.into_iter().filter_map(move |clause| {
        // WARNING: `clause` is not normalized (but we don't seem to use the fact that it should be)
        let clause = clause.as_trait_clause()?;
        let ty::ClausePolarity::Positive = clause.polarity() else { return None };
        let trait_ref = tcx.instantiate_bound_regions_with_erased(clause).trait_ref;
        if !matches!(tcx.def_kind(trait_ref.def_id), DefKind::Trait) {
            // Some bounds can be trait aliases and we skip them.
            // The implied bounds should already appear separately.
            return None;
        }
        Some(trait_ref)
    })
}

/// Return all the trait impls that appear in the proof trees of `clauses`.
///
/// `on_hypothesis` is called on the bounds that are not proved by a known impl: they are proved by a
/// hypothesis, or implied by one.
pub(crate) fn proof_tree_nodes<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    clauses: impl IntoIterator<Item = ty::Clause<'tcx>>,
    mut on_hypothesis: impl FnMut(TraitRef<'tcx>),
) -> Vec<DefId> {
    let mut nodes = Vec::new();
    let mut predicates: Vec<_> = trait_refs_of_clauses(tcx, clauses).collect();
    while let Some(trait_ref) = predicates.pop() {
        let Ok(trait_ref) = tcx.try_normalize_erasing_regions(
            typing_env,
            ty::set_aliases_to_non_rigid(tcx, trait_ref),
        ) else {
            tcx.dcx().delayed_bug("failed to normalize trait ref");
            continue;
        };
        let ImplSelection::Found(source) = select_trait_impl(tcx, typing_env, trait_ref) else {
            on_hypothesis(trait_ref);
            continue;
        };
        match source {
            ImplSource::UserDefined(source) => {
                nodes.push(source.impl_def_id);
                let clauses =
                    caller_bounds(tcx, tcx.param_env(source.impl_def_id)).collect::<Vec<_>>();
                let bounds = EarlyBinder::bind(tcx, clauses)
                    .instantiate(tcx, source.args)
                    .skip_normalization();
                predicates.extend(trait_refs_of_clauses(tcx, bounds));
            }
            ImplSource::Param(_) => on_hypothesis(trait_ref),
            ImplSource::Builtin(..)
                if trait_ref.def_id == tcx.lang_items().clone_trait().unwrap() =>
            {
                let field_tys: Box<dyn Iterator<Item = _>> = match trait_ref.self_ty().kind() {
                    TyKind::Tuple(tys) => Box::new(tys.iter()),
                    TyKind::Closure(_, subst) => Box::new(subst.as_closure().upvar_tys().iter()),
                    TyKind::FnDef(..) | TyKind::FnPtr(..) => Box::new(std::iter::empty()),
                    // Unsupported types: an error is reported when they are translated
                    ty @ (TyKind::CoroutineClosure(..)
                    | TyKind::Coroutine(..)
                    | TyKind::Pat(..)) => {
                        tcx.dcx().delayed_bug(format!("unsupported type {ty:?}"));
                        Box::new(std::iter::empty())
                    }
                    ty => unreachable!("Unexpected builtin impl of Clone for {ty:?}"),
                };
                predicates.extend(field_tys.map(|field_ty| {
                    TraitRef::from_assoc(
                        tcx,
                        tcx.lang_items().clone_trait().unwrap(),
                        tcx.mk_args_trait(field_ty, []),
                    )
                }));
            }
            ImplSource::Builtin(..) => {
                // The other builtin impls have no dependencies (as far as I understand)
            }
        }
    }
    nodes
}

/// For a method in a trait impl (`impl_item_id`), construct a `ParamEnv` that
/// combines bounds from the parent impl and bounds from the original declaration (`trait_item_id`)
fn param_env_for_termination(tcx: TyCtxt, trait_item_id: DefId, impl_item_id: DefId) -> ParamEnv {
    let impl_id = tcx.impl_of_assoc(impl_item_id).unwrap();
    let trait_ref = tcx.impl_trait_ref(impl_id).instantiate_identity().skip_normalization();
    let impl_item_args = erased_identity_for_item(tcx, impl_item_id);
    let args = impl_item_args.rebase_onto(tcx, impl_id, trait_ref.args);

    // Reverse engineered from `GenericPredicates::instantiate_into`
    let predicates = tcx.clauses_of(impl_id).instantiate_identity(tcx).clauses.into_iter();
    let predicates = predicates.chain(
        tcx.clauses_of(trait_item_id)
            .clauses
            .iter()
            .map(|(p, _)| EarlyBinder::bind(tcx, *p).instantiate(tcx, args)),
    );
    let unnormalized_env: Vec<_> = predicates.map(|p| p.skip_normalization()).collect();

    // Code from `param_env` in `rustc_ty_utils/src/ty.rs`
    let local_did = impl_item_id.as_local();
    let body_id = local_did.unwrap_or(CRATE_DEF_ID);
    let cause =
        rustc_trait_selection::traits::ObligationCause::misc(tcx.def_span(impl_item_id), body_id);
    // FIXME: We probably should not use this to normalize...
    normalize_param_env_or_error(tcx, unnormalized_env, cause)
}

/// Find path from `src` to `tgt` with at least one edge.
/// Returned path excludes `src` and includes `tgt`.
/// Returns the empty vector if no path exists.
pub(crate) fn find_path<N, E>(
    graph: &graph::DiGraph<N, E>,
    scc: &HashSet<graph::NodeIndex>,
    src: graph::NodeIndex,
    tgt: graph::NodeIndex,
) -> Vec<graph::NodeIndex> {
    let mut path = Vec::new();
    let mut visited = HashSet::new();
    let _ = find_path_from(graph, scc, src, tgt, &mut path, &mut visited);
    path
}

/// Find path from `src` to `tgt` with at least one edge.
/// Return `true` when the path is found, in which case the result can be read from `path`.
fn find_path_from<N, E>(
    graph: &graph::DiGraph<N, E>,
    scc: &HashSet<graph::NodeIndex>,
    src: graph::NodeIndex,
    tgt: graph::NodeIndex,
    path: &mut Vec<graph::NodeIndex>,
    visited: &mut HashSet<graph::NodeIndex>,
) -> bool {
    if !scc.contains(&src) || visited.contains(&src) {
        return false;
    }
    visited.insert(src);
    for n in graph.neighbors(src) {
        path.push(n);
        if n == tgt || find_path_from(graph, scc, n, tgt, path, visited) {
            return true;
        }
        path.pop();
    }
    false
}

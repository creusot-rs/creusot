use rustc_abi::FieldIdx;
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_macros::{TypeFoldable, TypeVisitable};
use rustc_middle::ty::{GenericArgKind, GenericArgs, List, Ty, TyCtxt, TyKind};
use rustc_type_ir::{AliasTy, AliasTyKind};
use why3::{Ident, Name, QName};

use crate::{
    ctx::TranslationCtx,
    naming::{ascii_item_name, field_name, lowercase_prefix, type_string, uppercase_prefix},
};

/// Dependencies between items and the resolution logic to find the 'monomorphic' forms accounting
/// for various Creusot hacks like the handling of closures.
///
/// These should be used both to power the cloning system and to order the overall translation of items in Creusot.
#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash, TypeVisitable, TypeFoldable)]
pub(crate) enum Dependency<'tcx> {
    Type(Ty<'tcx>),
    Item(DefId, GenericArgs<'tcx>),
    TyInvAxiom(Ty<'tcx>),
    ResolveAxiom(Ty<'tcx>),
    ClosureAccessor(DefId, GenericArgs<'tcx>, u32),
    TupleField(&'tcx List<Ty<'tcx>>, FieldIdx),
    Eliminator(DefId, GenericArgs<'tcx>),
    DynCast(Ty<'tcx>, Ty<'tcx>),
    PrivateFields(DefId, GenericArgs<'tcx>),
    PrivateResolve(DefId, GenericArgs<'tcx>),
    PrivateTyInv(DefId, GenericArgs<'tcx>),
    /// Sequence constructor
    Seq(usize), // FIXME: Add sequence literals to Why3
    /// Monomorphized axiom `(of_seq s).elts = s` to a fixed type of elements
    AxiomEltsOfSeq(Ty<'tcx>), // FIXME: Fix the Why3 bug that this avoids
}

impl<'tcx> Dependency<'tcx> {
    pub(crate) fn did(self) -> Option<(DefId, GenericArgs<'tcx>)> {
        match self {
            Dependency::Item(def_id, subst) => Some((def_id, subst)),
            Dependency::Type(t) => match t.kind() {
                TyKind::Adt(def, substs) => Some((def.did(), *substs)),
                TyKind::Closure(id, substs) => Some((*id, *substs)),
                &TyKind::Alias(
                    _,
                    AliasTy {
                        kind: AliasTyKind::Opaque { def_id } | AliasTyKind::Projection { def_id },
                        args,
                        ..
                    },
                ) => Some((def_id, args)),
                _ => None,
            },
            _ => None,
        }
    }

    // FIXME: this function should not be necessary, dependencies should not be created non-normalized
    pub(crate) fn erase_and_anonymize_regions(self, tcx: TyCtxt<'tcx>) -> Self {
        tcx.erase_and_anonymize_regions(self)
    }

    /// Generate a fresh Ident for dependencies that need a name.
    pub(crate) fn fresh_name(self, ctx: &TranslationCtx<'tcx>) -> DepName {
        let base = match self {
            Dependency::Type(ty) => {
                &lowercase_prefix("t_", &type_string(ctx.tcx, String::new(), ty))
            }
            Dependency::PrivateFields(did, _) => {
                assert_eq!(ctx.def_kind(did), DefKind::Struct);
                &(lowercase_prefix("t_", ctx.item_name(did).as_str()) + "__private")
            }
            Dependency::Item(did, subst) => &match ctx.def_kind(did) {
                DefKind::Closure => {
                    format!("closure{}", ctx.def_key(did).disambiguated_data.disambiguator)
                }
                DefKind::Field => field_name(ctx.item_name(did).as_str()),
                DefKind::Variant => uppercase_prefix("C_", ctx.item_name(did).as_str()),
                DefKind::Ctor(..) => lowercase_prefix("c_", ctx.item_name(did).as_str()),
                DefKind::Const { .. } | DefKind::AssocConst { .. } | DefKind::ConstParam => {
                    let Some(name) = ctx.opt_item_name(did) else {
                        return DepName::Unnamed;
                    };
                    lowercase_prefix("const_", name.as_str())
                }
                _ => {
                    let Some(name) = ctx.opt_item_name(did) else {
                        return DepName::Unnamed;
                    };
                    let name = name.as_str();
                    let mut name =
                        lowercase_prefix("f_", name.strip_suffix("_logic").unwrap_or(name));
                    let first_ty = if let Some(parent) = ctx.impl_of_assoc(did)
                        && let Some(trait_ref) = ctx.impl_opt_trait_ref(parent)
                    {
                        // AssocFn in a trait impl: get the instantiated Self type
                        // Skip normalization: we are generating names so it doesn't really matter
                        first_ty_arg(
                            trait_ref.instantiate(ctx.tcx, subst).skip_normalization().args,
                        )
                    } else {
                        // AssocFn in a trait or in an inherent impl: Self is the first argument in `subst`
                        // And for plain fn, also display the first type argument in its name.
                        first_ty_arg(subst)
                    };
                    if let Some(ty) = first_ty {
                        name = type_string(ctx.tcx, name, ty);
                    }
                    name
                }
            },
            Dependency::ClosureAccessor(_, _, ix) => &format!("c{ix}"),
            Dependency::TupleField(_, ix) => &format!("f{}", ix.as_u32()),
            Dependency::TyInvAxiom(..) => "inv_axiom",
            Dependency::ResolveAxiom(..) => "resolve_axiom",
            Dependency::Eliminator(did, _) => &ascii_item_name("elim_", ctx.tcx, did),
            Dependency::DynCast(source, target) => {
                &type_string(ctx.tcx, type_string(ctx.tcx, String::new(), target) + "_of", source)
            }
            Dependency::PrivateResolve(..) => "resolve__private",
            Dependency::PrivateTyInv(..) => "inv__private",
            Dependency::Seq(n) => &format!("seq{n}"),
            Dependency::AxiomEltsOfSeq(_) => return DepName::Unnamed,
        };
        DepName::Named(Ident::fresh_local(base))
    }
}

fn first_ty_arg(args: GenericArgs) -> Option<Ty> {
    args.iter()
        .filter_map(|arg| if let GenericArgKind::Type(ty) = arg.kind() { Some(ty) } else { None })
        .next()
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum DepName {
    /// This does not corresponds to a defined symbol
    Unnamed,
    /// This symbol is locally defined
    Named(Ident),
    /// UsedBuiltin: the symbols in the last argument must be acompanied by a `use` statement in Why3
    UsedBuiltin(QName),
}

impl DepName {
    pub fn ident(&self) -> Ident {
        match self {
            DepName::Unnamed => panic!("Unnamed item"),
            DepName::Named(nm) => *nm,
            DepName::UsedBuiltin(_) => {
                panic!("cannot get ident of used module {self:?}")
            }
        }
    }

    pub fn name(&self) -> Name {
        match self {
            DepName::Unnamed => panic!("Unnamed item"),
            DepName::Named(nm) => Name::local(*nm),
            DepName::UsedBuiltin(qname) => Name::Global(qname.clone().without_search_path()),
        }
    }

    pub fn as_builtin(&self) -> Option<&QName> {
        match self {
            DepName::UsedBuiltin(qname) => Some(qname),
            _ => None,
        }
    }
}

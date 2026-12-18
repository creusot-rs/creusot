use crate::translation::pearlite::visit::{visit_projections, visit_projections_mut};
use rustc_abi::{FieldIdx, VariantIdx};
use rustc_ast::{Mutability, visit::VisitorResult};
use rustc_hir::{HirId, def_id::DefId};
use rustc_macros::{TyDecodable, TyEncodable, TypeFoldable, TypeVisitable};
use rustc_middle::{
    mir::{Mutability::*, ProjectionElem},
    ty::{
        Const, EarlyBinder, GenericArgs, ParamConst, Ty, TyCtxt, TyKind, TypeFoldable,
        TypeVisitable, TypingEnv,
    },
};
use rustc_serialize::{Decodable, Decoder, Encodable, Encoder};
use rustc_span::{BlobDecoder, DUMMY_SP, Span, SpanEncoder, Symbol};
use rustc_type_ir::{FloatTy, IntTy, Interner, UintTy};
use std::{
    assert_matches,
    collections::{HashMap, HashSet},
};

mod from_thir;
mod normalize;
pub mod visit;

pub(crate) use from_thir::from_thir;
pub(crate) use normalize::{NormalizeError, normalize, try_normalize};

type Inputs<'tcx> = [(PIdent, Span, Ty<'tcx>)];

/// Information about the sort of Pearlite term to be constructed.
/// This is mainly to provide `from_thir` with the Why3 `Ident` of the arguments
/// of the enclosing function.
#[derive(Clone, Copy, Debug)]
pub enum TermSort<'tcx, 'a> {
    Contract(&'a Inputs<'tcx>),
    Logic(&'a Inputs<'tcx>),
    /// `forall` and mappings
    LogicClosure(&'a Inputs<'tcx>),
    Other,
}

/// Whether a term occurs inside a program function
#[derive(Clone, Copy, Debug)]
pub enum InProgram {
    No,
    Yes { in_ghost: bool },
}

#[derive(Copy, Clone, Debug, TyDecodable, TyEncodable, TypeFoldable, TypeVisitable)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Lt,
    Le,
    Ge,
    Gt,
    Eq,
    Ne,
    And,
    Or,
}

#[derive(Clone, Debug, TyDecodable, TyEncodable, TypeFoldable, TypeVisitable)]
pub enum UnOp {
    Not,
    Neg,
}

#[derive(Clone, Debug, TyDecodable, TyEncodable, TypeFoldable, TypeVisitable)]
pub struct Term<'tcx> {
    pub ty: Ty<'tcx>,
    pub kind: TermKind<'tcx>,
    pub span: Span,
}

#[derive(
    Copy, Clone, Debug, Eq, PartialEq, TyDecodable, TyEncodable, TypeFoldable, TypeVisitable,
)]
pub enum QuantKind {
    Forall,
    Exists,
}

#[derive(Clone, Debug, TyDecodable, TyEncodable, TypeFoldable, TypeVisitable)]
pub struct Trigger<'tcx>(pub(crate) Box<[Term<'tcx>]>);

pub type QuantBinder<'tcx> = Box<[(PIdent, Ty<'tcx>)]>;

pub type Projections<V, T> = Box<[ProjectionElem<V, T>]>;

/// Reuse why3 identifiers for fmir and pearlite ASTs.
pub type Ident = why3::Ident;

/// Pearlite Ident
/// This wrapper implements traits from rustc's API:
/// `TypeVisitable`, `TypeFoldable`, `Decodable`, `Encodable` (associated with the derive macros `TyDecodable` and `TyEncodable`).
/// Use `PIdent` inside types that will also implement those traits.
/// Otherwise, try to use `Ident` as much as possible for uniformity.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PIdent(pub Ident);

impl From<Ident> for PIdent {
    fn from(ident: Ident) -> Self {
        PIdent(ident)
    }
}

impl<I: Interner> TypeVisitable<I> for PIdent {
    fn visit_with<V>(&self, _: &mut V) -> <V as rustc_middle::ty::TypeVisitor<I>>::Result
    where
        V: rustc_middle::ty::TypeVisitor<I>,
    {
        V::Result::output()
    }
}

impl<I: Interner> TypeFoldable<I> for PIdent {
    fn try_fold_with<F>(
        self,
        _: &mut F,
    ) -> Result<Self, <F as rustc_middle::ty::FallibleTypeFolder<I>>::Error>
    where
        F: rustc_middle::ty::FallibleTypeFolder<I>,
    {
        Ok(self)
    }

    fn fold_with<F: rustc_type_ir::TypeFolder<I>>(self, _: &mut F) -> Self {
        self
    }
}

impl<T: Decoder> Decodable<T> for PIdent {
    fn decode(decoder: &mut T) -> Self {
        let id = decoder.read_u64();
        let path = why3::Symbol::intern(decoder.read_str());
        let name = decoder.read_str();
        PIdent(Ident::unsafe_build(name, path, id))
    }
}

impl<T: Encoder> Encodable<T> for PIdent {
    fn encode(&self, encoder: &mut T) {
        encoder.emit_u64(self.0.id());
        encoder.emit_str(&self.0.src().to_string());
        encoder.emit_str(&self.0.name().to_string());
    }
}

/// Reuse why3 identifiers for fmir and pearlite ASTs.
pub type QName = why3::QName;

/// Pearlite QName (same motivation as PIdent)
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PQName(pub QName);

impl From<QName> for PQName {
    fn from(qname: QName) -> Self {
        PQName(qname)
    }
}

impl<I: Interner> TypeVisitable<I> for PQName {
    fn visit_with<V>(&self, _: &mut V) -> <V as rustc_middle::ty::TypeVisitor<I>>::Result
    where
        V: rustc_middle::ty::TypeVisitor<I>,
    {
        V::Result::output()
    }
}

impl<I: Interner> TypeFoldable<I> for PQName {
    fn try_fold_with<F>(
        self,
        _: &mut F,
    ) -> Result<Self, <F as rustc_middle::ty::FallibleTypeFolder<I>>::Error>
    where
        F: rustc_middle::ty::FallibleTypeFolder<I>,
    {
        Ok(self)
    }

    fn fold_with<F: rustc_type_ir::TypeFolder<I>>(self, _: &mut F) -> Self {
        self
    }
}

impl<T: BlobDecoder> Decodable<T> for PQName {
    fn decode(decoder: &mut T) -> Self {
        let module: Vec<Symbol> = Decodable::decode(decoder);
        let module = module.into_iter().map(|s| s.as_str().into()).collect();
        let name = why3::Symbol::intern(decoder.read_str());
        PQName(QName { module, name })
    }
}

impl<T: SpanEncoder> Encodable<T> for PQName {
    fn encode(&self, encoder: &mut T) {
        self.0
            .module
            .iter()
            .map(|s| Symbol::intern(&s.to_string()))
            .collect::<Vec<Symbol>>()
            .encode(encoder);
        self.0.name.to_string().encode(encoder);
    }
}

#[derive(Clone, Debug, TyDecodable, TyEncodable, TypeFoldable, TypeVisitable)]
pub enum TermKind<'tcx> {
    Var(PIdent),
    Capture(FieldIdx),
    Lit(Literal),
    /// Will compile to `Seq.create $n [| $e0; ...; $e(n-1) |]`
    SeqLiteral(Box<[Term<'tcx>]>),
    Cast {
        arg: Box<Term<'tcx>>,
    },
    Coerce {
        arg: Box<Term<'tcx>>,
    },
    /// Constants. May get substituted using `instantiate` (via `TypeFoldable`).
    Const(Const<'tcx>),
    Assert {
        cond: Box<Term<'tcx>>,
    },
    Binary {
        op: BinOp,
        lhs: Box<Term<'tcx>>,
        rhs: Box<Term<'tcx>>,
    },
    Unary {
        op: UnOp,
        arg: Box<Term<'tcx>>,
    },
    Quant {
        kind: QuantKind,
        binder: QuantBinder<'tcx>,
        body: TermWithTriggers<'tcx>,
    },
    ConstItem {
        id: DefId,
        subst: GenericArgs<'tcx>,
    },
    Call {
        id: DefId,
        subst: GenericArgs<'tcx>,
        args: Box<[Term<'tcx>]>,
    },
    CallWhy {
        name: PQName,
        args: Box<[Term<'tcx>]>,
    },
    PrivateInv {
        term: Box<Term<'tcx>>,
    },
    PrivateResolve {
        term: Box<Term<'tcx>>,
    },
    Constructor {
        variant: VariantIdx,
        fields: Box<[Term<'tcx>]>,
    },
    Tuple {
        fields: Box<[Term<'tcx>]>,
    },
    Cur {
        term: Box<Term<'tcx>>,
    },
    Fin {
        term: Box<Term<'tcx>>,
    },
    Impl {
        lhs: Box<Term<'tcx>>,
        rhs: Box<Term<'tcx>>,
    },
    /// Pearlite matches must be non-empty.
    Match {
        scrutinee: Box<Term<'tcx>>,
        arms: Box<[(Pattern<'tcx>, Term<'tcx>)]>,
    },
    Let {
        pattern: Pattern<'tcx>,
        arg: Box<Term<'tcx>>,
        body: Box<Term<'tcx>>,
    },
    /// A field projection from a *struct* or *closure*.
    ///
    /// Unlike MIR projections this does *not* include projections from enums.
    /// It corresponds strictly to the syntactic projection f.x
    Projection {
        lhs: Box<Term<'tcx>>,
        idx: FieldIdx,
    },
    Old {
        term: Box<Term<'tcx>>,
    },
    Closure {
        arg: PIdent,
        arg_ty: Ty<'tcx>,
        body: Box<Term<'tcx>>,
    },
    Reborrow {
        inner: Box<Term<'tcx>>,
        projections: Projections<Term<'tcx>, Ty<'tcx>>,
    },
    /// Inferred preconditions for `(item, args)`
    Precondition {
        item: DefId,
        subst: GenericArgs<'tcx>,
        params: Box<[Term<'tcx>]>,
    },
    /// Inferred postconditions for `(item, args)`
    Postcondition {
        item: DefId,
        subst: GenericArgs<'tcx>,
        params: Box<[Term<'tcx>]>,
    },
    /// Instruction to annotate a term with its span
    /// This allows keeping track of sub-expressions that come directly from the Rust source,
    /// notably in trait refinement goals.
    Spanned(Box<Term<'tcx>>),
    /// Raw `HirId` can only appear in Pearlite terms inside programs, to be substituted
    /// during the translation to FMIR.
    /// FIXME: do the substitution on the fly so this constructor is unneeded.
    HirId(HirId),
}

#[derive(Clone, Debug, TyDecodable, TyEncodable, TypeFoldable, TypeVisitable)]
pub struct TermWithTriggers<'tcx> {
    pub triggers: Box<[Trigger<'tcx>]>,
    pub term: Box<Term<'tcx>>,
}

impl<'tcx> TermWithTriggers<'tcx> {
    pub fn no_triggers(self) -> Box<Term<'tcx>> {
        assert!(self.triggers.is_empty());
        self.term
    }
}

impl<I: Interner> TypeFoldable<I> for Literal {
    fn try_fold_with<F: rustc_middle::ty::FallibleTypeFolder<I>>(
        self,
        _: &mut F,
    ) -> Result<Self, F::Error> {
        Ok(self)
    }

    fn fold_with<F: rustc_type_ir::TypeFolder<I>>(self, _: &mut F) -> Self {
        self
    }
}

impl<I: Interner> TypeVisitable<I> for Literal {
    fn visit_with<V: rustc_middle::ty::TypeVisitor<I>>(&self, _: &mut V) -> V::Result {
        V::Result::output()
    }
}
#[derive(Clone, Debug)]
pub struct Float(pub f64);

impl<E: Encoder> Encodable<E> for Float {
    fn encode(&self, s: &mut E) {
        s.emit_u64(self.0.to_bits())
    }
}

impl<E: Decoder> Decodable<E> for Float {
    fn decode(s: &mut E) -> Float {
        Float(f64::from_bits(s.read_u64()))
    }
}

impl From<f64> for Float {
    fn from(value: f64) -> Self {
        Float(value)
    }
}

// FIXME: Clean up this type: clarify use of ZST, Function, Integer types
#[derive(Clone, Debug, TyDecodable, TyEncodable)]
pub enum Literal {
    Char(char),
    Bool(bool),
    IntDigits10(rustc_span::Symbol),
    MachSigned(i128, IntTy),
    MachUnsigned(u128, UintTy),
    Float(Float, FloatTy),
    String(String),
    Bytes(Box<[u8]>),
    ZST,
}

#[derive(Clone, Debug, TyDecodable, TyEncodable, TypeFoldable, TypeVisitable)]
pub struct Pattern<'tcx> {
    pub ty: Ty<'tcx>,
    pub kind: PatternKind<'tcx>,
    pub span: Span,
}

#[derive(Clone, Debug, TyDecodable, TyEncodable, TypeFoldable, TypeVisitable)]
pub enum PatternKind<'tcx> {
    // Subpatterns are always sorted by field index
    Constructor(VariantIdx, Box<[(FieldIdx, Pattern<'tcx>)]>),
    /// Matches the pointed element of a pointer, so for `Box<T>` it matches `T`,
    /// for mutable borrows it matches the *current* value
    Deref(Box<Pattern<'tcx>>),
    Tuple(Box<[Pattern<'tcx>]>),
    Wildcard,
    Binder(PIdent, Box<Pattern<'tcx>>),
    Bool(bool),
    Or(Box<[Pattern<'tcx>]>),
}

impl<'tcx> Pattern<'tcx> {
    pub(crate) fn span(mut self, sp: Span) -> Self {
        self.span = sp;
        self
    }

    pub(crate) fn bool(tcx: TyCtxt<'tcx>, b: bool) -> Self {
        Pattern { ty: tcx.types.bool, kind: PatternKind::Bool(b), span: DUMMY_SP }
    }

    pub(crate) fn wildcard(ty: Ty<'tcx>) -> Self {
        Pattern { ty, kind: PatternKind::Wildcard, span: DUMMY_SP }
    }

    pub(crate) fn binder(x: impl Into<PIdent>, ty: Ty<'tcx>) -> Self {
        Pattern {
            ty,
            kind: PatternKind::Binder(x.into(), Box::new(Pattern::wildcard(ty))),
            span: DUMMY_SP,
        }
    }

    pub(crate) fn binder_sp(x: impl Into<PIdent>, span: Span, ty: Ty<'tcx>) -> Self {
        Pattern::binder(x, ty).span(span)
    }

    pub(crate) fn deref(self, ty: Ty<'tcx>) -> Self {
        Pattern { ty, span: self.span, kind: PatternKind::Deref(Box::new(self)) }
    }

    pub(crate) fn constructor(
        variant: VariantIdx,
        fields: impl IntoIterator<Item = (FieldIdx, Pattern<'tcx>)>,
        ty: Ty<'tcx>,
    ) -> Self {
        Pattern {
            ty,
            kind: PatternKind::Constructor(variant, fields.into_iter().collect()),
            span: DUMMY_SP,
        }
    }

    pub(crate) fn tuple(fields: impl IntoIterator<Item = Pattern<'tcx>>, ty: Ty<'tcx>) -> Self {
        Pattern { ty, kind: PatternKind::Tuple(fields.into_iter().collect()), span: DUMMY_SP }
    }

    pub(crate) fn get_bool(&self) -> Option<bool> {
        match self.kind {
            PatternKind::Bool(b) => Some(b),
            _ => None,
        }
    }

    pub(crate) fn rename_binds(
        &mut self,
        binders: &mut HashMap<Ident, Ident>,
        seen: &mut HashSet<Ident>,
    ) {
        match &mut self.kind {
            PatternKind::Constructor(_, fields) => {
                fields.iter_mut().for_each(|(_, f)| f.rename_binds(binders, seen))
            }
            PatternKind::Tuple(fields) => {
                fields.iter_mut().for_each(|f| f.rename_binds(binders, seen))
            }
            PatternKind::Wildcard => {}
            PatternKind::Binder(s, pat) => {
                if seen.contains(&s.0) {
                    s.0 = binders[&s.0]
                } else {
                    let new_ident = s.0.refresh();
                    binders.insert(s.0, new_ident);
                    seen.insert(s.0);
                    s.0 = new_ident
                }
                pat.rename_binds(binders, seen);
            }
            PatternKind::Bool(_) => {}
            PatternKind::Deref(pointee) => pointee.rename_binds(binders, seen),
            PatternKind::Or(patterns) => {
                patterns.iter_mut().for_each(|p| p.rename_binds(binders, seen))
            }
        }
    }

    pub(crate) fn binds(&self, binders: &mut HashSet<Ident>) {
        match &self.kind {
            PatternKind::Constructor(_, fields) => {
                fields.iter().for_each(|(_, f)| f.binds(binders))
            }
            PatternKind::Tuple(fields) => fields.iter().for_each(|f| f.binds(binders)),
            PatternKind::Wildcard => {}
            PatternKind::Binder(s, pat) => {
                binders.insert(s.0);
                pat.binds(binders);
            }
            PatternKind::Bool(_) => {}
            PatternKind::Deref(pointee) => pointee.binds(binders),
            PatternKind::Or(patterns) => patterns.iter().for_each(|f| f.binds(binders)),
        }
    }

    /// Collect bound variables along with whether they represent "stricly smaller" values
    /// than the scrutinee (this is for the structural recursion check)
    pub(crate) fn binds_smaller(&self, strictly: bool, binders: &mut Vec<(Ident, bool)>) {
        match &self.kind {
            PatternKind::Constructor(_, fields) => {
                fields.iter().for_each(|(_, f)| f.binds_smaller(true, binders))
            }
            PatternKind::Tuple(fields) => {
                fields.iter().for_each(|f| f.binds_smaller(true, binders))
            }
            PatternKind::Wildcard => {}
            PatternKind::Binder(s, pat) => {
                binders.push((s.0, strictly));
                pat.binds_smaller(strictly, binders);
            }
            PatternKind::Bool(_) => {}
            PatternKind::Deref(pointee) => pointee.binds_smaller(strictly, binders),
            PatternKind::Or(patterns) => {
                patterns.iter().for_each(|f| f.binds_smaller(strictly, binders))
            }
        }
    }
}

impl<'tcx> Term<'tcx> {
    pub(crate) fn is_true(&self) -> bool {
        matches!(self.kind, TermKind::Lit(Literal::Bool(true)))
    }

    pub(crate) fn is_false(&self) -> bool {
        matches!(self.kind, TermKind::Lit(Literal::Bool(false)))
    }

    pub(crate) fn let_(
        pattern: Pattern<'tcx>,
        arg: Term<'tcx>,
        body: Term<'tcx>,
        span: Span,
    ) -> Self {
        Term {
            span,
            ty: body.ty,
            kind: TermKind::Let { pattern, arg: Box::new(arg), body: Box::new(body) },
        }
    }

    pub(crate) fn match_(
        self,
        arms: impl IntoIterator<Item = (Pattern<'tcx>, Term<'tcx>)>,
    ) -> Self {
        let arms = arms.into_iter().collect::<Box<[_]>>();
        Term {
            ty: arms[0].1.ty.clone(),
            kind: TermKind::Match { scrutinee: Box::new(self), arms },
            span: DUMMY_SP,
        }
    }

    pub(crate) fn unit(tcx: TyCtxt<'tcx>) -> Self {
        Term { ty: tcx.types.unit, kind: TermKind::Tuple { fields: Box::new([]) }, span: DUMMY_SP }
    }

    pub(crate) fn true_(tcx: TyCtxt<'tcx>) -> Self {
        Term { ty: tcx.types.bool, kind: TermKind::Lit(Literal::Bool(true)), span: DUMMY_SP }
    }

    pub(crate) fn false_(tcx: TyCtxt<'tcx>) -> Self {
        Term { ty: tcx.types.bool, kind: TermKind::Lit(Literal::Bool(false)), span: DUMMY_SP }
    }

    pub(crate) fn proj(self, idx: FieldIdx, ty: Ty<'tcx>) -> Self {
        Term { ty, span: self.span, kind: TermKind::Projection { lhs: Box::new(self), idx } }
    }

    pub(crate) fn tuple(tcx: TyCtxt<'tcx>, fields: impl IntoIterator<Item = Term<'tcx>>) -> Self {
        let fields: Box<[_]> = fields.into_iter().collect();
        let mut span = DUMMY_SP;
        let ty = Ty::new_tup_from_iter(
            tcx,
            fields.iter().map(|t| {
                span = span.until(t.span);
                t.ty
            }),
        );
        Term { ty, kind: TermKind::Tuple { fields }, span }
    }

    pub(crate) fn call_no_normalize(
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        subst: GenericArgs<'tcx>,
        args: impl IntoIterator<Item = Term<'tcx>>,
    ) -> Self {
        let ty = tcx.type_of(def_id).instantiate(tcx, subst).skip_normalization();
        let result = tcx.instantiate_bound_regions_with_erased(ty.fn_sig(tcx).output());
        let args = args.into_iter().collect();
        Term { ty: result, span: DUMMY_SP, kind: TermKind::Call { id: def_id, subst, args } }
    }

    pub(crate) fn call(
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        def_id: DefId,
        subst: GenericArgs<'tcx>,
        args: impl IntoIterator<Item = Term<'tcx>>,
    ) -> Self {
        let mut res = Self::call_no_normalize(tcx, def_id, subst, args);
        res.ty = tcx.normalize_erasing_regions(
            typing_env,
            EarlyBinder::bind(tcx, res.ty).instantiate_identity(),
        );
        res
    }

    pub(crate) fn call_why(
        name: QName,
        args: impl IntoIterator<Item = Term<'tcx>>,
        ty: Ty<'tcx>,
    ) -> Self {
        let name = PQName(name);
        let args = FromIterator::from_iter(args);
        Term { ty, kind: TermKind::CallWhy { name, args }, span: DUMMY_SP }
    }

    pub(crate) fn not(self) -> Self {
        Term {
            ty: self.ty,
            span: self.span,
            kind: TermKind::Unary { op: UnOp::Not, arg: Box::new(self) },
        }
    }

    pub(crate) fn var(ident: impl Into<PIdent>, ty: Ty<'tcx>) -> Self {
        Term { ty, kind: TermKind::Var(ident.into()), span: DUMMY_SP }
    }

    pub(crate) fn cur(self) -> Self {
        assert!(self.ty.is_mutable_ptr() && self.ty.is_ref(), "cannot cur type {:?}", self.ty);

        Term {
            ty: self.ty.builtin_deref(false).unwrap(),
            span: self.span,
            kind: TermKind::Cur { term: Box::new(self) },
        }
    }

    pub(crate) fn fin(self) -> Self {
        assert!(self.ty.is_mutable_ptr() && self.ty.is_ref(), "cannot final type {:?}", self.ty);

        Term {
            ty: self.ty.builtin_deref(false).unwrap(),
            span: self.span,
            kind: TermKind::Fin { term: Box::new(self) },
        }
    }

    pub(crate) fn deref(self) -> Self {
        if self.ty.is_box() || self.ty.ref_mutability() == Some(Not) {
            let ty = self.ty.builtin_deref(false).unwrap();
            self.coerce(ty)
        } else {
            assert_matches!(self.ty.kind(), TyKind::Ref(_, _, Mutability::Mut));
            self.cur()
        }
    }

    pub(crate) fn conj(self, rhs: Self) -> Self {
        if self.is_false() || rhs.is_true() {
            self
        } else if rhs.is_false() || self.is_true() {
            rhs
        } else {
            Term {
                ty: self.ty,
                span: self.span,
                kind: TermKind::Binary { op: BinOp::And, lhs: Box::new(self), rhs: Box::new(rhs) },
            }
        }
    }

    pub(crate) fn bin_op(self, ty: Ty<'tcx>, op: BinOp, rhs: Self) -> Self {
        Term {
            ty,
            span: self.span.until(rhs.span),
            kind: TermKind::Binary { op, lhs: Box::new(self), rhs: Box::new(rhs) },
        }
    }

    pub(crate) fn eq(self, tcx: TyCtxt<'tcx>, rhs: Self) -> Self {
        self.bin_op(tcx.types.bool, BinOp::Eq, rhs)
    }

    pub(crate) fn implies(self, rhs: Self) -> Self {
        if rhs.is_true() || self.is_true() {
            rhs
        } else if self.is_false() {
            Term { kind: TermKind::Lit(Literal::Bool(true)), ..self }
        } else {
            Term {
                ty: self.ty,
                span: rhs.span,
                kind: TermKind::Impl { lhs: Box::new(self), rhs: Box::new(rhs) },
            }
        }
    }

    pub(crate) fn forall_trig(
        self,
        binder: (PIdent, Ty<'tcx>),
        trigger: impl IntoIterator<Item = Trigger<'tcx>>,
    ) -> Self {
        self.quant(QuantKind::Forall, Box::new([binder]), trigger)
    }

    pub(crate) fn forall(self, binder: (PIdent, Ty<'tcx>)) -> Self {
        self.forall_trig(binder, [])
    }

    pub(crate) fn exists(self, binder: (PIdent, Ty<'tcx>)) -> Self {
        self.quant(QuantKind::Exists, Box::new([binder]), [])
    }

    pub(crate) fn quant(
        self,
        quant_kind: QuantKind,
        binder: QuantBinder<'tcx>,
        trigger: impl IntoIterator<Item = Trigger<'tcx>>,
    ) -> Self {
        assert!(self.ty.is_bool());
        if self.is_true() || self.is_false() {
            self
        } else {
            let trigger = trigger.into_iter().collect();
            Term {
                ty: self.ty,
                span: self.span,
                kind: TermKind::Quant {
                    kind: quant_kind,
                    binder,
                    body: TermWithTriggers { triggers: trigger, term: Box::new(self) },
                },
            }
        }
    }

    pub(crate) fn coerce(self, ty: Ty<'tcx>) -> Self {
        Term { ty, span: self.span, kind: TermKind::Coerce { arg: Box::new(self) } }
    }

    pub(crate) fn shr_ref(self, tcx: TyCtxt<'tcx>) -> Self {
        let ty = self.ty;
        self.coerce(Ty::new_ref(tcx, tcx.lifetimes.re_erased, ty, Mutability::Not))
    }

    pub(crate) fn shr_deref(self) -> Self {
        let ty = self.ty;
        assert_eq!(ty.ref_mutability(), Some(Not));
        self.coerce(ty.builtin_deref(false).unwrap())
    }

    pub(crate) fn int(int_ty: Ty<'tcx>, int: i128) -> Self {
        Term {
            ty: int_ty,
            kind: TermKind::Lit(Literal::IntDigits10(Symbol::intern(&int.to_string()))),
            span: DUMMY_SP,
        }
    }

    pub(crate) fn const_item(id: DefId, subst: GenericArgs<'tcx>, ty: Ty<'tcx>) -> Self {
        Term { ty, kind: TermKind::ConstItem { id, subst }, span: DUMMY_SP }
    }

    pub(crate) fn const_(c: Const<'tcx>, ty: Ty<'tcx>, span: Span) -> Self {
        Term { ty, span, kind: TermKind::Const(c) }
    }

    pub(crate) fn const_param(
        tcx: TyCtxt<'tcx>,
        param: ParamConst,
        ty: Ty<'tcx>,
        span: Span,
    ) -> Self {
        Term::const_(Const::new_param(tcx, param), ty, span)
    }

    pub(crate) fn span(mut self, sp: Span) -> Self {
        self.span = sp;
        self
    }

    pub(crate) fn spanned(self) -> Self {
        let ty = self.ty;
        let span = self.span;
        Term { kind: TermKind::Spanned(self.into()), ty, span }
    }

    /// Don't wrap `true` and `false` to enable simplification by `conj` and `implies`
    pub(crate) fn spanned_nontrivial(self) -> Self {
        if self.is_true() || self.is_false() { self } else { self.spanned() }
    }

    fn subst_(&mut self, bound: &HashMap<Ident, Ident>, subst: &impl Subst<'tcx>) {
        match &mut self.kind {
            TermKind::Var(v) => match bound.get(&v.0) {
                Some(w) => v.0 = *w,
                None if let Some(t) = subst.subst_ident(v.0) => self.kind = t,
                None => {}
            },
            TermKind::Lit(_)
            | TermKind::Capture(_)
            | TermKind::Const(_)
            | TermKind::ConstItem { .. } => {}
            TermKind::SeqLiteral(fields) => fields.iter_mut().for_each(|a| a.subst_(bound, subst)),
            TermKind::Cast { arg } => arg.subst_(bound, subst),
            TermKind::Coerce { arg } => arg.subst_(bound, subst),
            TermKind::Binary { lhs, rhs, .. } => {
                lhs.subst_(bound, subst);
                rhs.subst_(bound, subst)
            }
            TermKind::Unary { arg, .. } => arg.subst_(bound, subst),
            TermKind::Quant { binder, body, kind: _ } => {
                let mut bound = bound.clone();
                for (ident, _) in binder {
                    let new_ident = ident.0.refresh();
                    bound.insert(ident.0, new_ident);
                    ident.0 = new_ident;
                }
                body.subst_(&bound, subst);
            }
            TermKind::Call { args, .. } | TermKind::CallWhy { args, .. } => {
                args.iter_mut().for_each(|f| f.subst_(bound, subst))
            }
            TermKind::Constructor { fields, .. } => {
                fields.iter_mut().for_each(|f| f.subst_(bound, subst))
            }
            TermKind::Tuple { fields } => fields.iter_mut().for_each(|f| f.subst_(bound, subst)),
            TermKind::Cur { term } => term.subst_(bound, subst),
            TermKind::Fin { term } => term.subst_(bound, subst),
            TermKind::Impl { lhs, rhs } => {
                lhs.subst_(bound, subst);
                rhs.subst_(bound, subst)
            }
            TermKind::Match { scrutinee, arms } => {
                scrutinee.subst_(bound, subst);
                arms.iter_mut().for_each(|(pat, arm)| {
                    let mut bound = bound.clone();
                    pat.rename_binds(&mut bound, &mut HashSet::new());
                    arm.subst_(&bound, subst);
                })
            }
            TermKind::Let { pattern, arg, body } => {
                arg.subst_(bound, subst);
                let mut bound = bound.clone();
                pattern.rename_binds(&mut bound, &mut HashSet::new());
                body.subst_(&bound, subst);
            }
            TermKind::Projection { lhs, .. } => lhs.subst_(bound, subst),
            TermKind::Old { term } => term.subst_(bound, subst),
            TermKind::Closure { arg, arg_ty: _, body } => {
                let mut bound = bound.clone();
                let arg2 = arg.0.refresh();
                bound.insert(arg.0, arg2);
                arg.0 = arg2;
                body.subst_(&bound, subst);
            }
            TermKind::Reborrow { inner, projections } => {
                inner.subst_(bound, subst);
                visit_projections_mut(projections, |term| term.subst_(bound, subst))
            }
            TermKind::Assert { cond } => cond.subst_(bound, subst),
            TermKind::Precondition { params, .. } => {
                params.iter_mut().for_each(|p| p.subst_(bound, subst))
            }
            TermKind::Postcondition { params, .. } => {
                params.iter_mut().for_each(|p| p.subst_(bound, subst))
            }
            TermKind::PrivateInv { term } => term.subst_(bound, subst),
            TermKind::PrivateResolve { term } => term.subst_(bound, subst),
            TermKind::Spanned(term) => term.subst_(bound, subst),
            TermKind::HirId(id) => {
                if let Some(id) = subst.subst_hirid(*id) {
                    self.kind = id
                }
            }
        }
    }

    pub(crate) fn free_vars(&self) -> HashSet<Ident> {
        let mut free = HashSet::new();
        self.free_vars_inner(&HashSet::new(), &mut free);
        free
    }

    fn free_vars_inner(&self, bound: &HashSet<Ident>, free: &mut HashSet<Ident>) {
        match &self.kind {
            TermKind::Var(v) => {
                if !bound.contains(&v.0) {
                    free.insert(v.0);
                }
            }
            TermKind::Lit(_)
            | TermKind::Capture(_)
            | TermKind::Const(_)
            | TermKind::ConstItem { .. }
            | TermKind::HirId(_) => {}
            TermKind::SeqLiteral(fields) => {
                fields.iter().for_each(|a| a.free_vars_inner(bound, free))
            }
            TermKind::Cast { arg } => arg.free_vars_inner(bound, free),
            TermKind::Coerce { arg } => arg.free_vars_inner(bound, free),
            TermKind::Binary { lhs, rhs, .. } => {
                lhs.free_vars_inner(bound, free);
                rhs.free_vars_inner(bound, free)
            }
            TermKind::Unary { arg, .. } => arg.free_vars_inner(bound, free),
            TermKind::Quant { binder, body, .. } => {
                let mut bound = bound.clone();
                for (ident, _) in binder {
                    bound.insert(ident.0);
                }

                for t in body.triggers.iter().flat_map(|trig| &trig.0) {
                    t.free_vars_inner(&bound, free);
                }
                body.term.free_vars_inner(&bound, free);
            }
            TermKind::Call { args, .. } | TermKind::CallWhy { args, .. } => {
                for arg in args {
                    arg.free_vars_inner(bound, free);
                }
            }
            TermKind::Constructor { fields, .. } => {
                for field in fields {
                    field.free_vars_inner(bound, free);
                }
            }
            TermKind::Tuple { fields } => {
                for field in fields {
                    field.free_vars_inner(bound, free);
                }
            }
            TermKind::Cur { term } => term.free_vars_inner(bound, free),
            TermKind::Fin { term } => term.free_vars_inner(bound, free),
            TermKind::Impl { lhs, rhs } => {
                lhs.free_vars_inner(bound, free);
                rhs.free_vars_inner(bound, free)
            }
            TermKind::Match { scrutinee, arms } => {
                scrutinee.free_vars_inner(bound, free);
                for (pat, arm) in arms {
                    let mut bound = bound.clone();
                    pat.binds(&mut bound);
                    arm.free_vars_inner(&bound, free);
                }
            }
            TermKind::Let { pattern, arg, body } => {
                arg.free_vars_inner(bound, free);
                let mut bound = bound.clone();
                pattern.binds(&mut bound);
                body.free_vars_inner(&bound, free);
            }
            TermKind::Projection { lhs, .. } => lhs.free_vars_inner(bound, free),
            TermKind::Old { term } => term.free_vars_inner(bound, free),
            TermKind::Closure { arg, arg_ty: _, body } => {
                let mut bound = bound.clone();
                bound.insert(arg.0);
                body.free_vars_inner(&bound, free);
            }
            TermKind::Reborrow { inner, projections } => {
                inner.free_vars_inner(bound, free);
                visit_projections(projections, |term| term.free_vars_inner(bound, free))
            }
            TermKind::Assert { cond } => cond.free_vars_inner(bound, free),
            TermKind::Precondition { params, .. } => {
                params.iter().for_each(|p| p.free_vars_inner(bound, free))
            }
            TermKind::Postcondition { params, .. } => {
                params.iter().for_each(|p| p.free_vars_inner(bound, free))
            }
            TermKind::PrivateInv { term } => term.free_vars_inner(bound, free),
            TermKind::PrivateResolve { term } => term.free_vars_inner(bound, free),
            TermKind::Spanned(term) => term.free_vars_inner(bound, free),
        }
    }
}

impl<'tcx> TermWithTriggers<'tcx> {
    fn subst_(&mut self, bound: &HashMap<Ident, Ident>, subst: &impl Subst<'tcx>) {
        for t in self.triggers.iter_mut().flat_map(|trig| &mut trig.0) {
            t.subst_(bound, subst);
        }
        self.term.subst_(bound, subst);
    }
}

pub(crate) trait Substable<'tcx> {
    /// For each `(var, term)` in `inv_subst`, replace `var` by `term` in `self` (as
    /// long as `var` is not bound).
    ///
    /// # Example
    ///
    /// If `inv_subst` containts `("x", 5)`:
    /// - If `self` is `x == 1`, `self.subst(inv_subst)` is `5 + 1`
    /// - If `self` is `forall<x> x == 1`, `self.subst(inv_subst)` is still `forall<x> x == 1`
    fn subst_mut(&mut self, subst: &impl Subst<'tcx>);

    fn subst(mut self, subst: &impl Subst<'tcx>) -> Self
    where
        Self: Sized,
    {
        self.subst_mut(subst);
        self
    }
}

impl<'tcx> Substable<'tcx> for Term<'tcx> {
    fn subst_mut(&mut self, subst: &impl Subst<'tcx>) {
        self.subst_(&HashMap::new(), subst)
    }
}

impl<'tcx> Substable<'tcx> for TermWithTriggers<'tcx> {
    fn subst_mut(&mut self, subst: &impl Subst<'tcx>) {
        self.subst_(&HashMap::new(), subst);
    }
}

impl<'tcx> Substable<'tcx> for Trigger<'tcx> {
    fn subst_mut(&mut self, subst: &impl Subst<'tcx>) {
        self.0.subst_mut(subst)
    }
}

impl<'tcx, T: Substable<'tcx>> Substable<'tcx> for Option<T> {
    fn subst_mut(&mut self, subst: &impl Subst<'tcx>) {
        self.iter_mut().for_each(|t| t.subst_mut(subst))
    }
}

impl<'tcx, T: Substable<'tcx>> Substable<'tcx> for Vec<T> {
    fn subst_mut(&mut self, subst: &impl Subst<'tcx>) {
        self.iter_mut().for_each(|t| t.subst_mut(subst))
    }
}

impl<'tcx, T: Substable<'tcx>> Substable<'tcx> for Box<[T]> {
    fn subst_mut(&mut self, subst: &impl Subst<'tcx>) {
        self.iter_mut().for_each(|t| t.subst_mut(subst))
    }
}

impl<'tcx, T: Substable<'tcx>, U: Substable<'tcx>> Substable<'tcx> for (T, U) {
    fn subst_mut(&mut self, subst: &impl Subst<'tcx>) {
        self.0.subst_mut(subst);
        self.1.subst_mut(subst);
    }
}

pub(crate) trait Subst<'tcx> {
    fn subst_hirid(&self, _: HirId) -> Option<TermKind<'tcx>> {
        None
    }
    fn subst_ident(&self, _: Ident) -> Option<TermKind<'tcx>> {
        None
    }
}

impl<'tcx> Subst<'tcx> for HashMap<Ident, Ident> {
    fn subst_ident(&self, k: Ident) -> Option<TermKind<'tcx>> {
        self.get(&k).map(|&x| TermKind::Var(PIdent(x)))
    }
}

impl<'tcx> Subst<'tcx> for HashMap<Ident, TermKind<'tcx>> {
    fn subst_ident(&self, k: Ident) -> Option<TermKind<'tcx>> {
        self.get(&k).cloned()
    }
}

impl<'tcx, F: Fn(HirId) -> Option<TermKind<'tcx>>> Subst<'tcx> for F {
    fn subst_hirid(&self, id: HirId) -> Option<TermKind<'tcx>> {
        self(id)
    }
}

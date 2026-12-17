use crate::{
    logic::{Mapping, ops::IndexLogic},
    model::View,
    prelude::*,
};

#[logic(opaque)]
#[intrinsic("equal")]
pub fn equal<T: ?Sized>(_: T, _: T) -> bool {
    dead
}

#[logic(opaque)]
#[intrinsic("neq")]
pub fn neq<T: ?Sized>(_: T, _: T) -> bool {
    dead
}

#[logic(opaque)]
#[intrinsic("exists")]
pub fn exists<Tup: core::marker::Tuple, F: Fn<Tup, Output = bool>>(_: F) -> bool {
    dead
}

#[logic(opaque)]
#[intrinsic("forall")]
pub fn forall<Tup: core::marker::Tuple, F: Fn<Tup, Output = bool>>(_: F) -> bool {
    dead
}

#[logic(opaque)]
#[intrinsic("trigger")]
pub fn trigger<T, Trigger>(_: Trigger, _: T) -> T {
    dead
}

#[logic(opaque)]
#[intrinsic("implication")]
pub fn implication(_: bool, _: bool) -> bool {
    dead
}

#[logic(opaque)]
#[intrinsic("old")]
pub fn old<'a, T: ?Sized>(_: T) -> &'a T {
    dead
}

#[creusot::no_translate] // avoid the termination checker
#[logic(opaque)]
#[intrinsic("dead")]
#[allow(unconditional_recursion)]
pub fn dead<'a, T: ?Sized>() -> &'a T {
    dead
}

#[logic(opaque)]
#[intrinsic("variant_check")]
pub fn variant_check<R: crate::logic::WellFounded>(_: R) -> R {
    dead
}

#[logic(opaque)]
#[intrinsic("closure_result")]
pub fn closure_result<R: ?Sized>(_: R, _: R) {}

#[check(ghost)]
#[trusted]
#[intrinsic("snapshot_from_fn")]
pub const fn snapshot_from_fn<T: ?Sized, F: Fn() -> T>(_: F) -> Snapshot<T> {
    panic!()
}

// The parameter is a `dyn Fn` rather than a generic `F: Fn(&A) -> B` so that `A` and `B` appear in
// its type. This lets rustc propagate the expected type of the mapping to the signature of the
// closure before type-checking its body. With a generic `F`, the expected type is lost, and closure
// parameters must be annotated more often.
#[logic(opaque)]
#[intrinsic("mapping_from_fn")]
pub fn mapping_from_fn<A: ?Sized, B>(_: &dyn Fn(&A) -> B) -> Mapping<A, B> {
    dead
}

#[logic(opaque)]
#[intrinsic("seq_literal")]
pub fn seq_literal<T>(_: &[T]) -> crate::logic::Seq<T> {
    dead
}

#[logic(opaque)]
#[intrinsic("mode_var")]
pub fn mode() -> crate::mode::Mode {
    dead
}

// The following three traits make it possible to leverage auto-deref for these operators
// without importing the traits in the context.

#[diagnostic::on_unimplemented(
    message = "the type `{Self}` cannot be indexed by `{I}` in logic",
    label = "`{Self}` cannot be indexed by `{I}` in logic"
)]
pub trait IndexLogicStub<I: ?Sized>: IndexLogic<I> {
    #[logic]
    #[intrinsic("index_logic_stub")]
    fn __creusot_index_logic_stub(self, idx: I) -> Self::Item;
}

// FIXME: restore this attribute when it no longer suppresses the `on_unimplemented` message
// #[diagnostic::do_not_recommend]
impl<I: ?Sized, T: ?Sized + IndexLogic<I>> IndexLogicStub<I> for T {
    #[logic(opaque)]
    fn __creusot_index_logic_stub(self, _idx: I) -> Self::Item {
        dead
    }
}

#[diagnostic::on_unimplemented(
    message = "Cannot take the view of `{Self}`",
    label = "no implementation for `{Self}@`"
)]
pub trait ViewStub: View {
    #[logic]
    #[intrinsic("view_stub")]
    fn __creusot_view_stub(self) -> Self::ViewTy;
}

// FIXME: restore this attribute when it no longer suppresses the `on_unimplemented` message
// #[diagnostic::do_not_recommend]
impl<T: ?Sized + View> ViewStub for T {
    #[logic(opaque)]
    fn __creusot_view_stub(self) -> Self::ViewTy {
        dead
    }
}

#[logic(opaque)]
#[intrinsic("int_literal")]
pub fn int_literal(_: &str) -> crate::logic::Int {
    dead
}

#[intrinsic("ghost_begin")]
pub struct GhostBegin;

#[trusted]
#[check(ghost)]
#[requires(mode!().ghost())]
#[intrinsic("ghost_end")]
pub fn ghost_end<T>(x: T) -> Ghost<T> {
    Ghost::new(x)
}

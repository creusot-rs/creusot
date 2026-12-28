// The precondition of `f::<X>` depends on itself through the associated constant `X::P`,
// which would make it equal to its own negation.

extern crate creusot_std;
use creusot_std::prelude::*;

pub trait Tr {
    const P: fn();
}

pub mod m {
    use super::*;

    // The body is only visible in `m`
    #[logic(prophetic)]
    pub fn bad<T: Tr>() -> bool {
        !T::P.precondition(())
    }

    #[logic(prophetic)]
    #[ensures(bad::<T>() == !T::P.precondition(()))]
    pub fn lemma<T: Tr>() {}
}

#[requires(m::bad::<T>())]
pub fn f<T: Tr>() {}

pub struct X;

impl Tr for X {
    const P: fn() = f::<X>;
}

pub fn boom() {
    proof_assert!(m::lemma::<X>(); true);
    proof_assert!(X::P.precondition(()) == !X::P.precondition(()));
    proof_assert!(false);
}

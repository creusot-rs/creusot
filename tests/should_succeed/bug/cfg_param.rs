extern crate creusot_std;

use creusot_std::{
    invariant::Invariant,
    prelude::{Clone, *},
};

// `#[cfg]` and `#[cfg_attr]` attributes on function parameters used to make Creusot panic while
// looking for `#[creusot::open_inv]` parameters.

#[ensures(result == x)]
pub fn cfg_param(#[cfg(creusot)] x: u32, #[cfg(not(creusot))] x: u64) -> u32 {
    x
}

#[ensures(result == x)]
pub fn cfg_attr_param(#[cfg_attr(creusot, allow(unused_mut))] mut x: u32) -> u32 {
    x
}

#[derive(Clone, Copy)]
pub struct IsZero(pub i32);

impl Invariant for IsZero {
    #[logic(open(self), prophetic)]
    fn invariant(self) -> bool {
        pearlite! { self.0 == 0i32 }
    }
}

// The parameter must still be recognised as `#[creusot::open_inv]` after the expansion of
// `#[cfg_attr]`, so that the call below need not establish the invariant.
pub fn cfg_attr_open_inv(#[cfg_attr(creusot, creusot::open_inv)] _: IsZero) {}

pub fn cfg_attr_open_inv_call() {
    let mut a = IsZero(0);
    a.0 -= 1;
    cfg_attr_open_inv(a);
}

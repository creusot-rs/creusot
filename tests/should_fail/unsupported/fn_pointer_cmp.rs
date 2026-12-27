// rustc may merge functions with the same code, so `f` and `g` can have the same address
// even though they have different contracts.
#![allow(unpredictable_function_pointer_comparisons)]

extern crate creusot_std;
use creusot_std::prelude::*;

#[requires(x@ < 10)]
#[ensures(result == x)]
pub fn f(x: u32) -> u32 {
    x
}

#[requires(x@ >= 10)]
#[ensures(result == x)]
pub fn g(x: u32) -> u32 {
    x
}

pub fn eq() {
    let p: fn(u32) -> u32 = f;
    let q: fn(u32) -> u32 = g;
    if p == q {
        proof_assert!(p.precondition((0u32,)) == q.precondition((0u32,)));
        unreachable!()
    }
}

pub fn others(p: fn(), q: fn()) -> [bool; 5] {
    [p != q, p < q, p <= q, p > q, p >= q]
}

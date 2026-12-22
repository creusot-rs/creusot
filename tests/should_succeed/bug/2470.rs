#![allow(internal_features)]
extern crate creusot_std;
use creusot_std::prelude::*;

// The overflow check of signed operations in bitwise mode
// must use the signed value.

#[bitwise_proof]
#[rustc_inherit_overflow_checks]
#[requires(a@ == -1 && b@ == 1)]
#[ensures(result@ == 0)]
pub fn add(a: i32, b: i32) -> i32 {
    a + b
}

#[bitwise_proof]
#[rustc_inherit_overflow_checks]
#[requires(a@ == -1 && b@ == 1)]
#[ensures(result@ == -2)]
pub fn sub(a: i32, b: i32) -> i32 {
    a - b
}

#[bitwise_proof]
#[rustc_inherit_overflow_checks]
#[requires(a@ == -2 && b@ == 3)]
#[ensures(result@ == -6)]
pub fn mul(a: i32, b: i32) -> i32 {
    a * b
}

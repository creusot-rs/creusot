extern crate creusot_std;
use creusot_std::prelude::*;

#[ensures(result == 5.to_isize())]
pub fn to_isize() -> isize {
    5
}

pub enum A {
    X = 3,
    Y = 7,
    Z,
}

pub enum B {
    P,
    Q,
}

#[repr(u8)]
pub enum C {
    L = 200,
    M,
}

pub enum D {
    N = -3,
    O,
    P = D::N as isize + 10,
}

pub const K: A = A::Y;

#[ensures((A::Y as i64) == 7i64)]
#[ensures((A::Z as i64) == 8i64)]
#[ensures((B::Q as u8) == 1u8)]
#[ensures((C::M as u8) == 201u8)]
#[ensures((D::O as i32) == -2i32)]
#[ensures((D::P as i32) == 7i32)]
#[ensures((K as i64) == 7i64)]
pub fn variant_cast() {}

// Truncating casts are only specified in bitwise mode.
#[bitwise_proof]
#[ensures((C::M as i8) == -55i8)]
pub fn variant_cast_truncate() {}

#[ensures(a as u8 == 200u8 || a as u8 == 201u8)]
pub fn var_cast(a: C) {}

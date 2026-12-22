#![allow(invalid_nan_comparisons)]
extern crate creusot_std;
use creusot_std::{
    logic::{F32Logic, F64Logic},
    prelude::*,
};

// The negation flips the sign bit, also of NaNs. The bits of floats need `#[bitwise_proof]`.
#[bitwise_proof]
#[ensures(result == false)]
pub fn neg_nan_bits() -> bool {
    f64::NAN.to_bits() == (-f64::NAN).to_bits()
}

#[bitwise_proof]
#[ensures(result == 0xffc0_0000u32)]
pub fn neg_nan_bits_f32() -> u32 {
    (-f32::NAN).to_bits()
}

#[bitwise_proof]
#[ensures(F64Logic::from_f64(f64::NAN).is_nan())]
#[ensures(F32Logic::from_f32(f32::NAN).is_nan())]
#[ensures(F64Logic::from_f64(f64::INFINITY).is_infinite())]
#[ensures(F32Logic::from_f32(f32::NEG_INFINITY).is_infinite())]
#[ensures(f64::NEG_INFINITY < f64::MIN && f64::MAX < f64::INFINITY)]
#[ensures(0.0f64 < f64::MIN_POSITIVE && 0.0f32 < f32::EPSILON)]
pub fn constants() {}

// A NaN computed at runtime is a NaN, but its bits are unknown.
#[ensures(F64Logic::from_f64(result).is_nan())]
pub fn nan_div() -> f64 {
    let z = 0.0;
    z / z
}

// The program operations coincide with the logical ones, when the result is not a NaN.
#[requires(!F64Logic::from_f64(a + b).is_nan())]
#[ensures(result == a + b)]
pub fn add(a: f64, b: f64) -> f64 {
    a + b
}

#[ensures(!F32Logic::from_f32(a * b).is_nan() ==> result == a * b)]
pub fn mul_f32(a: f32, b: f32) -> f32 {
    a * b
}

#[ensures(F64Logic::from_f64(^x) == F64Logic::from_f64(*x) / F64Logic::from_f64(*y))]
pub fn div_assign(x: &mut f64, y: &f64) {
    *x /= y
}

#[ensures(result == 3.0f32)]
pub fn sum_f32() -> f32 {
    1.0 + 2.0
}

#[ensures(result == -a)]
pub fn neg(a: f64) -> f64 {
    -a
}

// The comparisons of programs are those of IEEE 754.
#[ensures(result == (a < b))]
pub fn lt(a: f64, b: f64) -> bool {
    a < b
}

#[ensures(result == F32Logic::from_f32(a).ieee_le(F32Logic::from_f32(b)))]
pub fn le_f32(a: f32, b: f32) -> bool {
    a <= b
}

#[ensures(result == F64Logic::from_f64(a).ieee_eq(F64Logic::from_f64(b)))]
pub fn eq(a: f64, b: f64) -> bool {
    a == b
}

#[bitwise_proof]
#[ensures(result == false)]
pub fn nan_eq() -> bool {
    f64::NAN == f64::NAN
}

#[bitwise_proof]
#[ensures(result == true)]
pub fn nan_ne() -> bool {
    f64::NAN != f64::NAN
}

#[ensures(result == true)]
pub fn zero_eq() -> bool {
    0.0 == -0.0
}

#[ensures(1.5f64 + 2.5f64 == 4.0f64)]
#[ensures(-(1.5f64) == 0.5f64 - 2.0f64)]
pub fn logic_ops() {}

// The sign of zero is kept by literals, in programs and in logic.
#[ensures(1.0f64 / result < 0.0f64)]
pub fn neg_zero() -> f64 {
    -0.0
}

#[ensures(1.0f32 / result > 0.0f32)]
pub fn pos_zero_f32() -> f32 {
    0.0
}

#[ensures(1.0f64 / -0.0f64 < 0.0f64)]
#[ensures(1.0f32 / 0.0f32 > 0.0f32)]
#[ensures(0.0f64 != -0.0f64)]
pub fn zeros_logic() {}

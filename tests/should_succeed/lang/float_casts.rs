extern crate creusot_std;
use creusot_std::{
    logic::{F32Logic, F64Logic, real::Real},
    prelude::*,
};

// Integers to floats

#[ensures(F64Logic::from_f64(result) == F64Logic::from_int(x@))]
#[ensures(F64Logic::from_f64(result)@ == Real::from_int(x@))]
pub fn i32_to_f64(x: i32) -> f64 {
    x as f64
}

#[ensures(F32Logic::from_f32(result) == F32Logic::from_int(x@))]
pub fn u128_to_f32(x: u128) -> f32 {
    x as f32
}

#[ensures(F32Logic::from_f32(result.0).is_zero())]
#[ensures(F64Logic::from_f64(result.1)@ == Real::from_int(3))]
#[ensures(F32Logic::from_f32(result.2)@ == Real::from_int(-2))]
pub fn constants() -> (f32, f64, f32) {
    (0u8 as f32, 3usize as f64, -2i64 as f32)
}

// Floats to integers: truncated, saturated, and 0 for NaN

#[ensures(x.is_nan() ==> result@ == 0)]
#[ensures(x.is_finite() && i32::MIN@ <= F64Logic::from_f64(x).to_int()
    && F64Logic::from_f64(x).to_int() <= i32::MAX@
    ==> result@ == F64Logic::from_f64(x).to_int())]
pub fn f64_to_i32(x: f64) -> i32 {
    x as i32
}

#[ensures(result.0@ == 2 && result.1@ == -2 && result.2@ == 0)]
pub fn truncate() -> (u8, i8, u64) {
    (2.5f32 as u8, -2.5f32 as i8, -0.5f64 as u64)
}

#[ensures(result.0@ == 255 && result.1@ == 0 && result.2@ == -128 && result.3@ == 127)]
pub fn saturate() -> (u8, u8, i8, i8) {
    (300.0f32 as u8, -1.0f32 as u8, -1000.0f64 as i8, 1000.0f64 as i8)
}

#[requires(F64Logic::from_f64(x).is_infinite())]
#[ensures(if x > 0.0f64 { result.0 == u128::MAX && result.1 == i128::MAX }
    else { result.0@ == 0 && result.1 == i128::MIN })]
pub fn infinities(x: f64) -> (u128, i128) {
    (x as u128, x as i128)
}

#[bitwise_proof]
#[requires(x.is_nan())]
#[ensures(result == 0u32)]
pub fn nan_bitwise(x: f32) -> u32 {
    x as u32
}

#[ensures(result == x)]
pub fn round_trip(x: i32) -> i32 {
    let y = x as f64;
    proof_assert!(F64Logic::from_int(x@).to_int() == x@);
    proof_assert!(F64Logic::from_int(x@).is_finite());
    y as i32
}

// Between floats

#[ensures(F64Logic::from_f64(result) == F32Logic::from_f32(x).to_f64_logic())]
#[ensures(x.is_nan() == result.is_nan())]
pub fn widen(x: f32) -> f64 {
    x as f64
}

#[ensures(F32Logic::from_f32(result) == F64Logic::from_f64(x).to_f32_logic())]
pub fn narrow(x: f64) -> f32 {
    x as f32
}

#[ensures(result.0 == 1.5f64 && result.1 == 0.25f32)]
pub fn float_constants() -> (f64, f32) {
    (1.5f32 as f64, 0.25f64 as f32)
}

// Too large for `f32`
#[ensures(result.is_infinite())]
pub fn narrow_overflow() -> f32 {
    1e300f64 as f32
}

#[requires(!x.is_nan())]
#[ensures(result == x)]
pub fn widen_narrow(x: f32) -> f32 {
    x as f64 as f32
}

// `From`
#[ensures(F64Logic::from_f64(result.0)@ == Real::from_int(7))]
#[ensures(result.1 == 1.5f64)]
#[ensures(F32Logic::from_f32(result.2)@ == Real::from_int(-3))]
pub fn from() -> (f64, f64, f32) {
    (f64::from(7u32), f64::from(1.5f32), f32::from(-3i8))
}

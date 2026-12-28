extern crate creusot_std;
use creusot_std::{logic::F64Logic, prelude::*};

#[ensures(result == x.is_nan())]
pub fn is_nan(x: f64) -> bool {
    x != x
}

#[ensures(result == (x.is_nan() || x.is_infinite()))]
pub fn classify(x: f64) -> bool {
    !x.is_finite()
}

#[ensures(x.is_nan() || !(result < 0.0f64))]
pub fn abs(x: f64) -> f64 {
    x.abs()
}

#[bitwise_proof]
#[ensures(result.0 == 3.0f64 && result.1 == -1.5f32)]
pub fn min_max() -> (f64, f32) {
    (2.0f64.max(3.0), f32::NAN.min(-1.5))
}

#[ensures(result.0 == 2.0f64 && result.1 == 3.0f64 && result.2 == -2.0f64)]
#[ensures(result.3 == 3.0f64 && result.4 == 2.0f64)]
pub fn round() -> (f64, f64, f64, f64, f64) {
    (2.5f64.floor(), 2.5f64.ceil(), (-2.5f64).trunc(), 2.5f64.round(), 2.5f64.round_ties_even())
}

#[ensures(result.0 == 3.0f64 && result.1 == 7.0f64)]
pub fn sqrt_mul_add() -> (f64, f64) {
    (9.0f64.sqrt(), 2.0f64.mul_add(3.0, 1.0))
}

#[requires(x < 0.0f64)]
#[ensures(result.is_nan())]
pub fn sqrt_neg(x: f64) -> f64 {
    x.sqrt()
}

#[ensures(result)]
pub fn sign() -> bool {
    (-0.0f64).is_sign_negative() && 0.0f64.is_sign_positive()
}

#[ensures(result == 0.0f32)]
pub fn default() -> f32 {
    f32::default()
}

#[ensures(F64Logic::from_f64(result) == F64Logic::from_f64(x) % F64Logic::from_f64(y))]
pub fn rem(x: f64, y: f64) -> f64 {
    x % y
}

#[ensures(result.is_nan())]
pub fn rem_zero(x: f64) -> f64 {
    x % 0.0
}

// The remainder has the sign of the dividend.
#[ensures(result == 1.5f64)]
pub fn rem_pos() -> f64 {
    5.5 % 2.0
}

#[ensures(result == -1.5f64)]
pub fn rem_neg() -> f64 {
    -5.5 % 2.0
}

#[ensures(x == 1.0f64 ==> result@ == 1)]
#[ensures(x == -0.0f64 ==> result@ == 0)]
#[ensures(x.is_nan() ==> result@ == 3)]
pub fn patterns(x: f64) -> u32 {
    match x {
        0.0 => 0,
        1.0 => 1,
        2.0..=3.0 => 2,
        _ => 3,
    }
}

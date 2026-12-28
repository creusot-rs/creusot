// WHY3PROVE
extern crate creusot_std;
use creusot_std::prelude::*;

// The conversion may round.
#[ensures(result == x)]
pub fn round_trip(x: i64) -> i64 {
    x as f64 as i64
}

// The bits of the NaN may change.
#[ensures(result == x)]
pub fn nan(x: f32) -> f32 {
    x as f64 as f32
}

// Check that the axioms are consistent.
#[ensures(false)]
pub fn consistency(x: u128, y: f64, z: f64) -> (f32, u8, f64) {
    (x as f32, y as u8, y % z)
}

#[ensures(false)]
pub fn consistency_constants() -> (f64, f32, u8, f64) {
    (0i32 as f64, u128::MAX as f32, f64::NAN as u8, -4.0 % 2.0)
}

// WHY3PROVE
use creusot_std::prelude::*;

// Floats are modelled with Why3's `ieee_float`, whose provers (and realizations) have a
// single NaN. In Rust, NaNs have a sign and a payload: this claim is false at runtime (`-`
// flips the sign bit, even of a NaN). It must stay unprovable, which would not be the case if
// the bits of a float were specified through its value in `ieee_float`.
#[bitwise_proof]
#[ensures(result)]
pub fn nan_bits_f64() -> bool {
    f64::NAN.to_bits() == (-f64::NAN).to_bits()
}

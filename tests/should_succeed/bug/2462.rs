extern crate creusot_std;
use creusot_std::prelude::*;

// Float literals must be translated to their exact value.

#[ensures(!result)]
pub fn small_fraction() -> bool {
    let x: f64 = 1.03125;
    x == 1.5
}

#[ensures(!result)]
pub fn subnormal() -> bool {
    let x: f64 = 1.668805393880401e-308;
    x == 5.562684646268003e-309
}

pub fn neg_zero() -> f64 {
    -0.0
}

pub fn big() -> f64 {
    1e23
}

pub fn small_fraction_f32() -> f32 {
    1.03125
}

pub fn subnormal_f32() -> f32 {
    1e-40
}

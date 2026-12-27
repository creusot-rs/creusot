extern crate creusot_std;
use creusot_std::{logic::real::Real, prelude::*};

// The modules `int.MinMax` and `real.MinMax` of Why3 have the same name.
#[logic]
#[builtin("real.MinMax.min")]
fn real_min(_: Real, _: Real) -> Real {
    dead
}

#[logic]
#[ensures(result == x.min(y))]
#[ensures(real_min(Real::from_int(x), Real::from_int(y)) == Real::from_int(result))]
pub fn min(x: Int, y: Int) -> Int {
    if x <= y { x } else { y }
}

// The operators on integers are always available, even when using those of the reals.
#[logic]
#[ensures(result == (x + y < z))]
pub fn add_lt(x: Int, y: Int, z: Int) -> bool {
    Real::from_int(x) + Real::from_int(y) < Real::from_int(z)
}

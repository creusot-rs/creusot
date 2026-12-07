extern crate creusot_std;
use creusot_std::prelude::*;

#[opaque]
pub fn program() {}

#[logic]
#[opaque]
pub fn logic() -> Int {
    0
}

// Contracts that depend on themselves through a cast to a function pointer in Pearlite.

extern crate creusot_std;
use creusot_std::prelude::*;

#[requires(!(direct as fn()).precondition(()))]
pub fn direct() {}

#[logic(prophetic)]
pub fn bad() -> bool {
    !(indirect as fn()).precondition(())
}

#[requires(bad())]
pub fn indirect() {}

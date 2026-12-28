// Logic functions do not exist at run time, so they cannot be cast to function pointers.

extern crate creusot_std;
use creusot_std::prelude::*;

#[logic]
pub fn not(b: bool) -> bool {
    !b
}

pub fn in_program() {
    let _f: fn(bool) -> bool = not;
}

pub fn in_ghost() {
    ghost! { not as fn(bool) -> bool };
}

#[logic]
pub fn in_logic() -> fn(bool) -> bool {
    not as fn(bool) -> bool
}

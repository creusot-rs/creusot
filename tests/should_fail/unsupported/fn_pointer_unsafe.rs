// Unsafe function pointers do not implement `Fn`, so they have no precondition or postcondition.

extern crate creusot_std;
use creusot_std::prelude::*;

pub fn f() {}

pub fn cast() {
    proof_assert! { (f as unsafe fn()) == (f as unsafe fn()) };
}

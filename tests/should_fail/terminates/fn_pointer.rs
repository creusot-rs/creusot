// Nothing is known about the termination of a function pointer, so it can only be called in program code.

extern crate creusot_std;
use creusot_std::prelude::*;

#[check(terminates)]
#[requires(f.precondition(()))]
pub fn call_in_terminates(f: fn()) {
    f()
}

#[requires(f.precondition(()))]
pub fn call_in_ghost(f: fn()) {
    ghost! { f() };
}

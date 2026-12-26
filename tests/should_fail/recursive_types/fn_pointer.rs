extern crate creusot_std;

// Without the restriction, `A` could hold a function whose contract
// is the negation of the contract of the function that it holds.
pub struct A(pub fn(A));

pub struct B(pub fn() -> Option<Box<B>>);

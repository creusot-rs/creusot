#![allow(ambiguous_wide_pointer_comparisons)]
extern crate creusot_std;

// Unlike slice pointers, these pointers have no logical order.
pub fn lt<T: ?Sized>(p: *const T, q: *const T) -> bool {
    p < q
}

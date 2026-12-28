#![allow(unpredictable_function_pointer_comparisons)]
extern crate creusot_std;

// Different functions may have the same address: this must not be the logical equality.
pub fn eq(f: fn(), g: fn()) -> bool {
    f == g
}

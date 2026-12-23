#![allow(unused)]

extern crate creusot_std;

use creusot_std::prelude::*;

// Alias terms with operators that bind looser than (or as loose as) `==`
// must be parenthesized when desugared to `result == ...`.

#[logic_alias(x != 0i64)]
fn is_nonzero(x: i64) -> bool {
    x != 0
}

#[logic_alias(a || b)]
fn or(a: bool, b: bool) -> bool {
    a || b
}

#[ensures(result == (x != 0i64 || b))]
fn use_both(x: i64, b: bool) -> bool {
    or(is_nonzero(x), b)
}

#[ensures(is_nonzero(x) == (x != 0i64))]
#[ensures(or(false, b) == b)]
fn use_in_spec(x: i64, b: bool) {}

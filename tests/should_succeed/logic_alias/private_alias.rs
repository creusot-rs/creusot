extern crate creusot_std;

use creusot_std::prelude::*;

#[logic]
pub fn is_odd_logic(a: i64) -> bool {
    a & 1i64 != 0i64
}

// The alias is checked against the body of `is_odd`...
#[logic_alias(private is_odd_logic)]
pub fn is_odd(x: i64) -> bool {
    x & 1 != 0
}

// ... and `is_odd` can be used in specifications, where it means `is_odd_logic`...
#[ensures(is_odd(x) == is_odd_logic(x))]
pub fn is_odd_spec(x: i64) {}

// ... but callers only see the other postconditions.
#[logic_alias(private x == 0i64)]
#[ensures(result ==> x == 0i64)]
pub fn is_zero(x: i64) -> bool {
    x == 0
}

#[ensures(result ==> x == 0i64)]
pub fn use_is_zero(x: i64) -> bool {
    is_zero(x)
}

#[ensures(is_zero(x) == (x == 0i64))]
pub fn is_zero_in_spec(x: i64) {}

#[prophetic_alias(private ^x)]
pub fn final_value(x: &mut i64) -> i64 {
    *x = 0;
    0
}

// A logic function named `private` can still be used as an alias.
#[logic]
pub fn private(x: i64) -> i64 {
    x
}

#[logic_alias(private)]
pub fn id(x: i64) -> i64 {
    x
}

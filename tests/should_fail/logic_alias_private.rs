// WHY3PROVE
extern crate creusot_std;
use creusot_std::prelude::*;

#[logic_alias(private x == 0i64)]
pub fn is_zero(x: i64) -> bool {
    x == 0
}

#[ensures(result == (x == 0i64))]
pub fn use_is_zero(x: i64) -> bool {
    // INTENT: Should not pass, the postcondition of a private alias is not visible to callers.
    is_zero(x)
}

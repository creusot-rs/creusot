// WHY3PROVE
extern crate creusot_std;
use creusot_std::{ghost::perm::Perm, prelude::*};

// `p` may be one past the end of an allocation directly followed by the one of `q`:
// `p == q` does not allow accessing the memory of `q` through `p`.
#[requires(*perm.ward() == q)]
pub fn read_via(p: *const u8, q: *const u8, perm: Ghost<&Perm<*const u8>>) -> u8 {
    if p == q { *unsafe { Perm::as_ref(p, perm) } } else { 0 }
}

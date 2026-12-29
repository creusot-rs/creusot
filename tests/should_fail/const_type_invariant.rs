// WHY3PROVE
extern crate creusot_std;
use creusot_std::prelude::*;

pub struct False;
impl Invariant for False {
    #[logic]
    fn invariant(self) -> bool {
        false
    }
}

// Check that the type invariant of a constant is not assumed when verifying this constant.
pub const C: False = False;

pub trait Tr {
    const C: False;
}

impl Tr for u8 {
    const C: False = False;
}

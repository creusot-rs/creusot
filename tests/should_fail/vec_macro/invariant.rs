// WHY3PROVE
extern crate creusot_std;
use creusot_std::prelude::*;

pub struct Even(u32);

impl Invariant for Even {
    #[logic(open(self), prophetic)]
    fn invariant(self) -> bool {
        pearlite! { self.0@ % 2 == 0 }
    }
}

// The type invariant of the elements must be checked
pub fn broken_invariant() {
    let _ = vec![Even(4), Even(3)];
}

// Checks that unions don't cause a crash
extern crate creusot_std;
use creusot_std::prelude::*;

pub union DummyUnion {
    _field1: usize,
    _field2: isize,
}

pub fn x(_: DummyUnion) {}

// Using unions is only allowed in trusted code
#[trusted]
pub fn trusted() -> isize {
    let u = DummyUnion { _field1: 1 };
    unsafe { u._field2 }
}

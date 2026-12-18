extern crate creusot_std;

pub union U {
    _x: u32,
    _y: i32,
}

pub fn construct() -> U {
    U { _x: 1 }
}

extern crate creusot_std;
use creusot_std::prelude::*;

pub union U {
    pub x: u32,
    pub y: i32,
}

#[logic(open)]
pub fn construct() -> U {
    U { x: 1u32 }
}

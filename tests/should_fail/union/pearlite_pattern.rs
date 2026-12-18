extern crate creusot_std;
use creusot_std::prelude::*;

pub union U {
    pub x: u32,
    pub y: i32,
}

#[logic(open)]
pub fn pattern(u: U) -> bool {
    match u {
        U { x: _ } => true,
    }
}

#![allow(unsafe_op_in_unsafe_fn)]
extern crate creusot_std;
use creusot_std::prelude::*;

pub union U {
    pub x: u32,
    pub y: i32,
}

#[logic(open)]
pub unsafe fn field(u: U) -> u32 {
    u.x
}

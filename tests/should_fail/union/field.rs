extern crate creusot_std;

pub union U {
    x: u32,
    _y: i32,
}

pub fn write(u: &mut U) {
    u.x = 1;
}

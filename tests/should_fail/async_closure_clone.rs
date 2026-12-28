// Async closures have a builtin impl of `Clone`, which used to cause an ICE.
extern crate creusot_std;

pub fn need_clone<T: Clone>(_: T) {}

pub fn f(x: u32) {
    let c = async move || x;
    need_clone(c)
}

pub fn g(x: u32) {
    let c = async move || x;
    let _ = c.clone();
}

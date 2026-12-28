// Tests casts of functions and closures to function pointers, and calls of function pointers.

extern crate creusot_std;
use creusot_std::prelude::*;

#[requires(x@ < 1000)]
#[ensures(result@ == x@ + 1)]
pub fn incr(x: u32) -> u32 {
    x + 1
}

#[requires(x@ < 1000)]
#[ensures(result@ == x@ + 2)]
pub fn incr_twice(x: u32) -> u32 {
    let f: fn(u32) -> u32 = incr;
    let y = f(x);
    y + 1
}

#[requires(f.precondition((x,)))]
#[ensures(f.postcondition((x,), result))]
pub fn apply(f: fn(u32) -> u32, x: u32) -> u32 {
    f(x)
}

pub fn pass_pointer() {
    let y = apply(incr, 3);
    proof_assert! { y@ == 4 };
}

pub fn closure_to_pointer() {
    let f: fn(u32) -> u32 = #[requires(x@ < 10)]
    #[ensures(result@ == 2 * x@)]
    |x: u32| x + x;
    let y = f(4);
    proof_assert! { y@ == 8 };
}

#[ensures(result == if b { x } else { y })]
pub fn select(b: bool, x: u32, y: u32) -> u32 {
    if b { x } else { y }
}

pub fn several_args() {
    let f = select as fn(bool, u32, u32) -> u32;
    let y = f(false, 1, 2);
    proof_assert! { y == 2u32 };
}

pub fn no_args() -> u32 {
    #[ensures(result == 7u32)]
    fn seven() -> u32 {
        7
    }
    let f: fn() -> u32 = seven;
    let y = f();
    proof_assert! { y == 7u32 };
    y
}

#[ensures(^x == v)]
pub fn set(x: &mut u32, v: u32) {
    *x = v
}

pub fn mutable_borrow() {
    let f: fn(&mut u32, u32) = set;
    let mut x = 0;
    f(&mut x, 5);
    proof_assert! { x == 5u32 };
}

#[ensures(result == x)]
pub fn id_ref<'a>(x: &'a u32) -> &'a u32 {
    x
}

pub fn higher_ranked() {
    let f: for<'a> fn(&'a u32) -> &'a u32 = id_ref;
    let x = 3;
    let y = *f(&x);
    proof_assert! { y == 3u32 };
}

pub struct Handler {
    pub callback: fn(u32) -> u32,
}

#[requires(h.callback.precondition((x,)))]
#[ensures(h.callback.postcondition((x,), result))]
pub fn call_field(h: &Handler, x: u32) -> u32 {
    (h.callback)(x)
}

pub fn use_field() {
    let h = Handler { callback: incr };
    let y = call_field(&h, 1);
    proof_assert! { y@ == 2 };
}

#[requires(f.precondition((x,)))]
#[ensures(f.postcondition_once((x,), result))]
pub fn call_once<F: FnOnce(u32) -> u32>(f: F, x: u32) -> u32 {
    f(x)
}

#[requires(f.precondition((x,)))]
#[ensures(f.postcondition((x,), result))]
pub fn call_generic<F: Fn(u32) -> u32>(f: F, x: u32) -> u32 {
    f(x)
}

pub fn as_generic_arg() {
    let f: fn(u32) -> u32 = incr;
    let y = call_generic(f, 1);
    let z = call_once(f, y);
    proof_assert! { z@ == 3 };
}

#[ensures(result == x)]
pub fn id<T>(x: T) -> T {
    x
}

pub fn generic<T>(x: T) -> T {
    let f: fn(T) -> T = id::<T>;
    f(x)
}

pub const INCR: fn(u32) -> u32 = incr;

#[ensures(result@ == 2)]
pub fn use_const() -> u32 {
    INCR(1)
}

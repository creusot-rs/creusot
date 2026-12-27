// Tests casts of functions to function pointers in Pearlite.

extern crate creusot_std;
use creusot_std::prelude::*;

#[requires(x@ < 1000)]
#[ensures(result@ == x@ + 1)]
pub fn incr(x: u32) -> u32 {
    x + 1
}

pub fn in_assertion() {
    proof_assert! { (incr as fn(u32) -> u32).precondition((3u32,)) };
    proof_assert! { !(incr as fn(u32) -> u32).precondition((1000u32,)) };
    proof_assert! {
        forall<r: u32> (incr as fn(u32) -> u32).postcondition((3u32,), r) ==> r@ == 4
    };
}

#[logic(open, prophetic)]
pub fn accepts(f: fn(u32) -> u32, x: u32) -> bool {
    f.precondition((x,))
}

#[logic(prophetic)]
#[ensures(accepts(incr, 3u32))]
pub fn implicit_cast() {}

#[logic(open)]
pub fn id_pointer<T>() -> fn(T) -> T {
    id::<T> as fn(T) -> T
}

#[ensures(result == x)]
pub fn id<T>(x: T) -> T {
    x
}

#[logic(prophetic)]
#[requires(id_pointer::<T>().postcondition((x,), y))]
#[ensures(x == y)]
pub fn generic<T>(x: T, y: T) {}

pub trait Tr {
    #[requires(self.ok())]
    fn method(self);

    #[logic]
    fn ok(self) -> bool;
}

#[logic(prophetic)]
#[requires(inv(x) && x.ok())]
#[ensures((T::method as fn(T)).precondition((x,)))]
pub fn trait_method<T: Tr>(x: T) {}

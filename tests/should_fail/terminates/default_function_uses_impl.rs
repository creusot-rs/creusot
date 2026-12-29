extern crate creusot_std;
use creusot_std::prelude::*;

// The definition of `m` is visible by the impl.
pub trait Tr {
    #[logic(open)]
    #[ensures(false)]
    fn m() {
        f::<Self>()
    }
}

#[logic]
#[ensures(false)]
pub fn f<T: Tr + ?Sized>() {
    T::m()
}

// `m` is not redefined, but its default definition uses this impl.
impl Tr for i32 {}

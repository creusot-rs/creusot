extern crate creusot_std;
use creusot_std::prelude::*;

pub trait Tr {
    #[logic]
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

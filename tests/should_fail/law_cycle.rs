extern crate creusot_std;
use creusot_std::prelude::*;

pub trait Tr {
    #[logic]
    fn p(self) -> bool;

    #[logic(law)]
    #[ensures(a.p())]
    fn law(a: Self);
}

pub struct S;

impl Tr for S {
    #[logic(open)]
    fn p(self) -> bool {
        true
    }

    #[logic(law)]
    fn law(a: Self) {
        helper(a)
    }
}

#[logic]
#[ensures(a.p())]
fn helper(a: S) {}

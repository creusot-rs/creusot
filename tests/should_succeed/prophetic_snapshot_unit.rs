extern crate creusot_std;
use creusot_std::prelude::*;

mod opaque {
    use creusot_std::prelude::*;

    pub trait Trait {
        type GAT;
    }

    impl<T> Trait for T {
        type GAT = ();
    }

    #[logic]
    pub fn mystery(i: i32) -> bool {
        i >= 3i32
    }

    #[logic]
    #[ensures(i == 10i32 ==> mystery(i))]
    pub fn lemma(i: i32) {}

    #[logic]
    #[ensures(i == 10i32 ==> mystery(i))]
    pub fn lemma_normalize(i: i32) -> <Vec<usize> as Trait>::GAT {}
}

pub fn prophetic_unit() {
    let mut i = 0;
    let b = &mut i;
    snapshot!(opaque::lemma(^b));
    snapshot!(opaque::lemma_normalize(^b));
    snapshot!(|_a: i32| {
        opaque::lemma(^b);
    };);
    *b = 10;
    proof_assert!(opaque::mystery(i));
}

extern crate creusot_std;
use creusot_std::prelude::*;

mod my_module {
    use creusot_std::prelude::*;

    #[logic]
    pub fn p(i: Int) -> bool {
        i >= 3
    }

    #[logic(opaque)]
    #[requires(i >= 3)]
    #[ensures(p(i))]
    pub fn p_lemma(i: Int) {}
}

pub fn f() {
    //We cannot prove the assertion directly, as the definition of
    //p is not visible from here
    snapshot!(
        #[trigger(my_module::p(i))]
        |i| if i >= 3 {
            my_module::p_lemma(i)
        }
    );
    proof_assert!(forall<i> i >= 3 ==> my_module::p(i));
}

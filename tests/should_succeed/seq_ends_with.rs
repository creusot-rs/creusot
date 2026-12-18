extern crate creusot_std;
use creusot_std::prelude::*;

pub fn ends_with() {
    proof_assert!(seq![1, 2, 3].ends_with(seq![2, 3]));
    proof_assert!(seq![1, 2, 3].ends_with(seq![3]));
    proof_assert!(seq![1, 2, 3].ends_with(seq![1, 2, 3]));
    proof_assert!(seq![1, 2, 3].ends_with(Seq::empty()));
    proof_assert!(!seq![1, 2, 3].ends_with(seq![1, 2]));
    proof_assert!(!seq![1, 2, 3].ends_with(seq![1, 3]));
    proof_assert!(!seq![2, 3].ends_with(seq![1, 2, 3]));
}

extern crate creusot_std;
use creusot_std::{prelude::*, std::clone::Clone};

#[derive(Clone)]
pub struct WithHiddenField(u32);

pub fn check_cloned_private() {
    let x = WithHiddenField(42);
    let y = x.clone();
    // Checks that this code sees the postcondition despite private field.
    proof_assert!(y.0 == x.0);
}

pub mod module {
    use creusot_std::{prelude::*, std::clone::Clone};

    #[derive(Clone)]
    pub struct WithHiddenField(pub(crate) u32);
}

pub fn check_cloned_pub_crate() {
    let x = module::WithHiddenField(42);
    let y = x.clone();
    // Checks that this code sees the postcondition despite pub(crate) field.
    proof_assert!(y.0 == x.0);
}

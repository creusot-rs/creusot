extern crate creusot_std;
use creusot_std::prelude::{Default, proof_assert};

#[derive(Default)]
pub struct Unit;

#[derive(Default)]
pub struct Tuple(pub i32, pub i64);

#[derive(Default)]
pub struct Named<T> {
    pub x: i32,
    pub y: T,
}

#[derive(Default)]
pub enum EUnit {
    X,
    #[default]
    Y,
}

#[derive(Default)]
pub enum ETuple {
    #[default]
    A(i32, i32),
    B {
        x: Vec<i32>,
    },
}

#[derive(Default)]
pub enum ENamed<T, U> {
    #[default]
    A {
        x: T,
        y: U,
    },
    B,
}

#[derive(Default)]
pub struct WithHiddenField(u32);

pub fn check_default_private() {
    let x = WithHiddenField::default();
    proof_assert!(x.0@ == 0);
}

pub mod module {
    use creusot_std::prelude::Default;

    #[derive(Default)]
    pub struct WithHiddenField(pub(crate) u32);
}

pub fn check_default_pub_crate() {
    let x = module::WithHiddenField::default();
    proof_assert!(x.0@ == 0);
}

// Distinct Rust names that have the same encoding, or that would be written in the same file.
#![allow(non_snake_case, non_camel_case_types, uncommon_codepoints, dead_code)]
extern crate creusot_std;
use creusot_std::prelude::*;

pub enum Enum {
    a,
    C_a,
}

#[ensures(match x { Enum::a => result@ == 0, Enum::C_a => result@ == 1 })]
pub fn variants(x: Enum) -> u32 {
    match x {
        Enum::a => 0,
        Enum::C_a => 1,
    }
}

pub struct Struct {
    pub A: u32,
    pub f_A: u32,
}

pub struct Struct2 {
    pub A: u32,
    pub f_A: u32,
}

#[ensures(result.0 == x.A && result.1 == x.f_A && result.2 == y.f_A)]
pub fn fields(x: Struct, y: Struct2) -> (u32, u32, u32) {
    (x.A, x.f_A, y.f_A)
}

pub mod m1 {
    use creusot_std::{ghost::invariant::declare_namespace, prelude::*};
    declare_namespace! { A }
}

pub mod m2 {
    use creusot_std::{ghost::invariant::declare_namespace, prelude::*};
    declare_namespace! { A }
}

pub fn namespaces() {
    proof_assert!(m1::A() != m2::A());
}

// These functions must have different module names, even when ignoring the case.
pub fn f() {
    pub fn __() {}
    pub fn ___() {}
    pub fn underscore() {}
}
pub fn F() {}

// `G` has no module, so `g` is not renamed.
pub const G: u32 = 1;
pub fn g() {}

// Functions in closures, which have no name
pub fn closures() {
    let _ = || {
        fn h() {}
        h()
    };
    let _ = || {
        fn h() {}
        h()
    };
}

pub fn é() {}
pub fn _233_() {}

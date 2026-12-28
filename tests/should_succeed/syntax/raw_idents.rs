// Raw identifiers are supported everywhere, in particular by the macros.
#![allow(non_camel_case_types)]
extern crate creusot_std;
use creusot_std::{
    ghost::invariant::{Namespace, declare_namespace},
    prelude::*,
    std::{
        clone::Clone,
        cmp::{Eq, Ord, PartialEq, PartialOrd},
    },
};

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, DeepModel)]
#[DeepModelTy(derive(PartialOrdLogic, OrdLogic))]
pub struct r#struct {
    pub r#fn: u32,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, DeepModel)]
#[DeepModelTy(derive(PartialOrdLogic, OrdLogic))]
pub enum r#enum {
    r#match { r#ref: u32, r#in: u32 },
    r#loop(u32),
}

#[ensures(match x {
    r#enum::r#match { r#ref, .. } => result == r#ref,
    r#enum::r#loop(r#in) => result == r#in,
})]
pub fn r#impl(x: r#enum) -> u32 {
    match x {
        r#enum::r#match { r#ref, .. } => r#ref,
        r#enum::r#loop(r#in) => r#in,
    }
}

pub trait r#trait {
    type r#type;
    #[logic]
    fn r#fn(self) -> Int;
    #[ensures(result@ == self.r#fn())]
    fn r#mut(self) -> u32;
}

#[logic(open)]
#[variant(r#in)]
#[requires(r#in >= 0)]
#[ensures(result == 0)]
pub fn r#while(r#in: Int) -> Int {
    if r#in == 0 { 0 } else { r#while(r#in - 1) }
}

pub fn r#for(r#in: u32) {
    let mut r#mut = 0u32;
    #[invariant(r#mut@ <= r#in@)]
    #[variant(r#in@ - r#mut@)]
    while r#mut < r#in {
        r#mut += 1;
    }
    proof_assert!(r#mut == r#in);
    let r#fn = #[ensures(result == r#let)]
    |r#let: u32| r#let;
    let r#ref = r#fn(1);
    proof_assert!(r#ref@ == 1);
}

declare_namespace! { r#dyn }

#[logic(open)]
pub fn namespace() -> Namespace {
    r#dyn()
}

extern_spec! {
    mod r#core {
        mod r#ascii {
            #[requires(r#c@ < 128)]
            fn r#escape_default(r#c: u8) -> std::ascii::EscapeDefault;
        }
    }
}

pub fn call_extern() {
    let _ = std::ascii::escape_default(1);
}

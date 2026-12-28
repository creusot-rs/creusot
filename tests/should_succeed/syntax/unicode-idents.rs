// CREUSOT_ARG=--span-mode=relative
// Names that are not valid in Why3 must be encoded. This includes the name of this file, which
// is used in the names of spans.
#![allow(uncommon_codepoints, mixed_script_confusables, non_snake_case, non_camel_case_types)]
extern crate creusot_std;
use creusot_std::{
    ghost::invariant::{Namespace, declare_namespace},
    prelude::*,
};

pub struct Été {
    pub é: u32,
    pub è: u32,
}

pub enum 类型 {
    É { é: u32 },
    变(u32),
    ß,
}

#[ensures(match x {
    类型::É { é } => result == é,
    类型::变(ß) => result == ß,
    类型::ß => result == été.é,
})]
pub fn 函数(x: 类型, été: Été) -> u32 {
    match x {
        类型::É { é } => é,
        类型::变(ß) => ß,
        类型::ß => été.é,
    }
}

#[logic(open)]
pub fn ñ<Ω>(变: Seq<Ω>) -> bool {
    pearlite! { forall<µ: Int> 0 <= µ && µ < 变.len() ==> 变[µ] == 变[µ] }
}

declare_namespace! { É }

#[logic(open)]
pub fn namespace() -> Namespace {
    É()
}

pub fn call_namespace() {
    proof_assert!(namespace() == É());
}

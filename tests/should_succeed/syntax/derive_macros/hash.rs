#![allow(dead_code)]

extern crate creusot_std;
use creusot_std::{
    prelude::*,
    std::hash::Hash,
};

#[derive(Hash, DeepModel)]
pub enum EmptyEnum {}

#[derive(Hash, DeepModel)]
pub struct UnitStruct;

#[derive(Hash, DeepModel)]
pub struct PublicNamedStruct {
    pub foo: u32,
    pub bar: u64,
}

#[derive(Hash, DeepModel)]
pub struct PrivateNamedStruct {
    foo: u32,
    bar: u64,
}

#[derive(Hash, DeepModel)]
pub struct Newtype(u32);

#[derive(Hash, DeepModel)]
pub struct PublicTupleStruct(pub u32, pub u64);

#[derive(Hash, DeepModel)]
pub struct PrivateTupleStruct {
    foo: u32,
    bar: u32,
}

#[derive(Hash, DeepModel)]
pub struct ManyFields {
    a: u32,
    b: u32,
    c: u32,
    d: u32,
    e: u32,
}

#[derive(Hash, DeepModel)]
pub struct LargeTupleStruct(u32, u32, u32, u32);

#[derive(Hash, DeepModel)]
pub enum CLikeEnum {
    Foo,
    Bar,
}

#[derive(Hash, DeepModel)]
pub enum CLikeEnumWithInitialDiscriminant {
    Foo = 42,
    Bar,
}

#[derive(Hash, DeepModel)]
pub enum CLikeEnumWithAllDiscriminants {
    Foo = 42,
    Bar = 100,
}

#[derive(Hash, DeepModel)]
pub enum CLikeEnumWithMixedDiscriminants {
    A = 42,
    B,
    C = 10,
    D,
}

#[derive(Hash, DeepModel)]
pub enum TupleEnum {
    Foo(u32),
    Bar(u64),
}

#[derive(Hash, DeepModel)]
pub enum NamedEnumSingleField {
    Foo { foo: u32 },
    Bar { bar: u64 },
}

#[derive(Hash, DeepModel)]
pub enum NamedEnumMultipleFields {
    Foo { foo: u32, bar: i8 },
    Bar { foo: u64, bar: u16, baz: char },
}

#[derive(Hash, DeepModel)]
pub enum ManyFieldsEnum {
    A(u32, u32, u32, u32),
    B(u32, u32, u32, u32, u32),
}

#[derive(Hash, DeepModel)]
pub enum ReverseFieldCountEnum {
    A { a: u32, b: u32, c: u32 },
    B { a: u32 },
}

#[derive(Hash, DeepModel)]
pub enum MixedEnum {
    Foo(u32),
    Bar { foo: u32, bar: i16 },
    Baz,
}

#[derive(Hash, DeepModel)]
pub enum ReverseMixedEnum {
    Empty,
    One(u32),
    Two(u32, u32),
    AnotherEmpty,
}

#[derive(Hash, DeepModel)]
pub struct GenericStruct<T> {
    first: T,
    second: T,
}

#[derive(Hash, DeepModel)]
pub enum GenericEnum<T> {
    A(T),
    B { first: T, second: T },
}

#[derive(Hash, DeepModel)]
pub struct MultipleGenerics<A, B, C> {
    a: A,
    b: B,
    c: C,
}

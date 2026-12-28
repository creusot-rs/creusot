// The recursive type check treats `PhantomData<T>` as if it contained a `T`.
#![allow(unused)]
extern crate creusot_std;
use core::marker::PhantomData;

pub struct UnderArray(PhantomData<[UnderArray; 2]>);

// `PhantomData` can be used to mark a parameter as not strictly positive.
pub struct NotPositive<T>(PhantomData<fn(T)>);

pub struct UnderNotPositive(NotPositive<UnderNotPositive>);

// The associated type may contain the parameter of `PhantomData`.
pub trait Tr {
    type Assoc;
}

impl<T> Tr for PhantomData<T> {
    type Assoc = Vec<T>;
}

pub struct Wrap<T: Tr>(T::Assoc);

pub struct UnderAssoc(Wrap<PhantomData<UnderAssoc>>);

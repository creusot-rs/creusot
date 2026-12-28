// `PhantomData<T>` is strictly positive in `T`.
extern crate creusot_std;
use core::marker::PhantomData;
use creusot_std::prelude::*;

pub struct Direct(pub PhantomData<Direct>);

pub struct Nested(pub PhantomData<(u32, Option<Box<Nested>>)>);

pub trait Tr {
    type Assoc;
}

pub struct UnderAssoc<T: Tr>(pub PhantomData<UnderAssoc<T>>, pub T::Assoc);

pub struct Id<T> {
    pub id: usize,
    pub phantom: PhantomData<T>,
}

pub struct Node {
    pub elem: u32,
    pub next: Option<Id<Node>>,
}

#[ensures(match node.next { None => result == 0usize, Some(next) => result == next.id })]
pub fn next(node: &Node) -> usize {
    match &node.next {
        None => 0,
        Some(next) => next.id,
    }
}

#[ensures(result == Direct(PhantomData))]
pub fn direct() -> Direct {
    Direct(PhantomData)
}

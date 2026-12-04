use crate::{
    logic::FMap,
    prelude::*,
    std::iter::{ExactSizeIteratorSpec, IteratorSpec},
};
#[cfg(feature = "nightly")]
use std::alloc::Allocator;
use std::collections::hash_map::*;
#[cfg(creusot)]
use std::{
    default::Default,
    hash::{BuildHasher, Hash},
};

#[cfg(feature = "nightly")]
impl<K: DeepModel, V, S, A: Allocator> View for HashMap<K, V, S, A> {
    type ViewTy = FMap<K::DeepModelTy, V>;

    #[logic(opaque)]
    fn view(self) -> Self::ViewTy {
        dead
    }
}

/// A generalized projection for use in `seq_map`.
/// `Self` is either `V`, `&V`, `&mut V`.
pub trait ToValue<N, V> {
    #[logic(prophetic)]
    fn to_value(self) -> V;
}

impl<V> ToValue<(), V> for V {
    #[logic(open, inline)]
    fn to_value(self) -> V {
        pearlite! { self }
    }
}

impl<V> ToValue<(), V> for &V {
    #[logic(open, inline)]
    fn to_value(self) -> V {
        pearlite! { *self }
    }
}

pub struct Cur;
pub struct Fin;

impl<V> ToValue<Cur, V> for &'_ mut V {
    #[logic(open, inline)]
    fn to_value(self) -> V {
        pearlite! { *self }
    }
}

impl<V> ToValue<Fin, V> for &'_ mut V {
    #[logic(open, prophetic, inline)]
    fn to_value(self) -> V {
        pearlite! { ^self }
    }
}

/// The map `m` and the sequence `s` contain the same key-value pairs
/// up to some projections
#[logic(open, prophetic)]
pub fn seq_map<K: DeepModel, V, V1, N>(_: N, m: FMap<K::DeepModelTy, V>, s: Seq<(K, V1)>) -> bool
where
    V1: ToValue<N, V>,
{
    pearlite! {
        m.len() == s.len()
        && (forall<k0, v1> s.contains((k0, v1)) ==> m.lookup(k0.deep_model()) == Some(v1.to_value()))
        && forall<k: K::DeepModelTy, v: V>
            m.lookup(k) == Some(v)
            ==> exists<k0, v1> s.contains((k0, v1)) && k0.deep_model() == k && v1.to_value() == v
    }
}

#[logic(open)]
pub fn unique_key<K: DeepModel, V>(s: Seq<(K, V)>) -> bool {
    pearlite! {
        forall<i, j> 0 <= i && i < s.len() && 0 <= j && j < s.len()
            && s[i].0.deep_model() == s[j].0.deep_model()
            ==> i == j
    }
}

extern_spec! {
    impl<K: DeepModel, V> HashMap<K, V, RandomState> {
        #[ensures(result@ == FMap::empty())]
        fn new() -> Self;
    }

    impl<K: DeepModel + Eq + Hash, V, S: BuildHasher, A: Allocator> HashMap<K, V, S, A> {
        #[ensures(match result {
            None => !self@.contains(&k.deep_model()),
            Some(v) => self@.lookup(k.deep_model()) == Some(*v),
        })]
        fn get<'a, Q: ?Sized>(&'a self, k: &Q) -> Option<&'a V>
        where
            K: std::borrow::Borrow<Q>,
            Q: DeepModel<DeepModelTy = K::DeepModelTy> + Hash + Eq;

        #[ensures((^self)@ == (*self)@.add(k.deep_model(), v))]
        #[ensures(self@.lookup(k.deep_model()) == result)]
        fn insert(&mut self, k: K, v: V) -> Option<V>;
    }

    impl<K: DeepModel, V, S, A: Allocator> HashMap<K, V, S, A> {
        #[ensures(seq_map((), self@, result@))]
        #[ensures(unique_key(result@))]
        fn iter(&self) -> Iter<'_, K, V>;

        #[ensures(seq_map(Cur, (*self)@, result@))]
        #[ensures(seq_map(Fin, (^self)@, result@))]
        #[ensures(unique_key(result@))]
        fn iter_mut(&mut self) -> IterMut<'_, K, V>;
    }

    impl<K: DeepModel, V, S, A: Allocator> IntoIterator for HashMap<K, V, S, A> {
        #[ensures(seq_map((), self@, result@))]
        #[ensures(unique_key(result@))]
        fn into_iter(self) -> IntoIter<K, V, A>;
    }

    impl<'a, K: DeepModel, V, S, A: Allocator> IntoIterator for &'a HashMap<K, V, S, A> {
        #[ensures(seq_map((), self@, result@))]
        #[ensures(unique_key(result@))]
        fn into_iter(self) -> Iter<'a, K, V>;
    }

    impl<'a, K: DeepModel, V, S, A: Allocator> IntoIterator for &'a mut HashMap<K, V, S, A> {
        #[ensures(seq_map(Cur, (*self)@, result@))]
        #[ensures(seq_map(Fin, (^self)@, result@))]
        #[ensures(unique_key(result@))]
        fn into_iter(self) -> IterMut<'a, K, V>;
    }

    impl<K: Eq + Hash + DeepModel, V, S: BuildHasher + Default> FromIterator<(K, V)>
        for HashMap<K, V, S>
    {
        #[requires(T::into_iter.precondition((iter,)))]
        #[ensures(exists<into_iter: T::IntoIter, prod: Seq<(K, V)>, done: &mut T::IntoIter>
            T::into_iter.postcondition((iter,), into_iter) &&
            into_iter.produces(prod, *done) && done.completed() && resolve(^done) &&
            forall<k: K::DeepModelTy, v: V> (result@.lookup(k) == Some(v))
                == (exists<i, k1: K> 0 <= i && i < prod.len() && k1.deep_model() == k && prod[i] == (k1, v)
                    && forall<j> i < j && j < prod.len() ==> prod[j].0.deep_model() != k)
        )]
        fn from_iter<T: IntoIterator<Item = (K, V), IntoIter: IteratorSpec>>(iter: T) -> Self;
    }
}

#[cfg(feature = "nightly")]
impl<K: DeepModel, V, A: Allocator> View for IntoIter<K, V, A> {
    type ViewTy = Seq<(K, V)>;

    #[logic(opaque)]
    fn view(self) -> Self::ViewTy {
        dead
    }
}

#[cfg(feature = "nightly")]
impl<K: DeepModel, V, A: Allocator> IteratorSpec for IntoIter<K, V, A> {
    #[logic(open, prophetic, inline)]
    fn produces(self, visited: Seq<Self::Item>, o: Self) -> bool {
        pearlite! {
            self@ == visited.concat(o@)
        }
    }

    #[logic(open, prophetic)]
    fn completed(&mut self) -> bool {
        pearlite! { resolve(self) && self@.is_empty() }
    }

    #[logic(law)]
    fn produces_refl(self) {}

    #[logic(law)]
    fn produces_trans(a: Self, ab: Seq<Self::Item>, b: Self, bc: Seq<Self::Item>, c: Self) {}
}

extern_spec! {
    impl<K: DeepModel, V, A: Allocator> Iterator for IntoIter<K, V, A>  {
        #[ensures(result.0@ == self@.len())]
        #[ensures(result.1 == Some(result.0))]
        fn size_hint(&self) -> (usize, Option<usize>);
    }
}

#[cfg(feature = "nightly")]
impl<K: DeepModel, V, A: Allocator> ExactSizeIteratorSpec for IntoIter<K, V, A> {
    #[logic(law)]
    fn size_hint_exact(&self, r: (usize, Option<usize>)) {}
}

impl<'a, K: DeepModel, V> View for Iter<'a, K, V> {
    type ViewTy = Seq<(&'a K, &'a V)>;

    #[logic(opaque)]
    fn view(self) -> Self::ViewTy {
        dead
    }
}

impl<'a, K: DeepModel, V> IteratorSpec for Iter<'a, K, V> {
    #[logic(open, prophetic, inline)]
    fn produces(self, visited: Seq<Self::Item>, o: Self) -> bool {
        pearlite! {
            self@ == visited.concat(o@)
        }
    }

    #[logic(open, prophetic)]
    fn completed(&mut self) -> bool {
        pearlite! { resolve(self) && self@.is_empty() }
    }

    #[logic(law)]
    fn produces_refl(self) {}

    #[logic(law)]
    fn produces_trans(a: Self, ab: Seq<Self::Item>, b: Self, bc: Seq<Self::Item>, c: Self) {}
}

extern_spec! {
    impl<'a, K: DeepModel, V> Iterator for Iter<'a, K, V>  {
        #[ensures(result.0@ == self@.len())]
        #[ensures(result.1 == Some(result.0))]
        fn size_hint(&self) -> (usize, Option<usize>);
    }
}

impl<'a, K: DeepModel, V> ExactSizeIteratorSpec for Iter<'a, K, V> {
    #[logic(law)]
    fn size_hint_exact(&self, r: (usize, Option<usize>)) {}
}

impl<'a, K: DeepModel, V> View for IterMut<'a, K, V> {
    type ViewTy = Seq<(&'a K, &'a mut V)>;

    #[logic(opaque)]
    fn view(self) -> Self::ViewTy {
        dead
    }
}

impl<'a, K: DeepModel, V> IteratorSpec for IterMut<'a, K, V> {
    #[logic(open, prophetic, inline)]
    fn produces(self, visited: Seq<Self::Item>, o: Self) -> bool {
        pearlite! {
            self@ == visited.concat(o@)
        }
    }

    #[logic(open, prophetic)]
    fn completed(&mut self) -> bool {
        pearlite! { resolve(self) && self@.is_empty() }
    }

    #[logic(law)]
    fn produces_refl(self) {}

    #[logic(law)]
    fn produces_trans(a: Self, ab: Seq<Self::Item>, b: Self, bc: Seq<Self::Item>, c: Self) {}
}

extern_spec! {
    impl<'a, K: DeepModel, V> Iterator for IterMut<'a, K, V>  {
        #[ensures(result.0@ == self@.len())]
        #[ensures(result.1 == Some(result.0))]
        fn size_hint(&self) -> (usize, Option<usize>);
    }
}

impl<'a, K: DeepModel, V> ExactSizeIteratorSpec for IterMut<'a, K, V> {
    #[logic(law)]
    fn size_hint_exact(&self, r: (usize, Option<usize>)) {}
}

#[cfg(not(feature = "nightly"))]
mod impls {
    use crate::{logic::FMap, prelude::*, std::iter::ExactSizeIteratorSpec};
    use std::collections::hash_map::{HashMap, IntoIter};

    impl<K: DeepModel, V, S> View for HashMap<K, V, S> {
        type ViewTy = FMap<K::DeepModelTy, V>;
    }
    impl<K: DeepModel, V> View for IntoIter<K, V> {
        type ViewTy = Seq<(K, V)>;
    }
    impl<K: DeepModel, V> IteratorSpec for IntoIter<K, V> {}
    impl<K: DeepModel, V> ExactSizeIteratorSpec for IntoIter<K, V> {}
}

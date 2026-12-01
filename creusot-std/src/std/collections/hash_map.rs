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
        #[ensures(self@ == result@)]
        fn iter(&self) -> Iter<'_, K, V>;

        #[ensures(forall<k: K::DeepModelTy> (*self)@.contains(&k) == (^self)@.contains(&k))]
        #[ensures(forall<k: K::DeepModelTy> (*self)@.contains(&k) == result@.contains(&k))]
        #[ensures(forall<k: K::DeepModelTy> (*self)@.contains(&k) ==> (*self)@[k] == *result@[k] && (^self)@[k] == ^result@[k])]
        fn iter_mut(&mut self) -> IterMut<'_, K, V>;
    }

    impl<K: DeepModel, V, S, A: Allocator> IntoIterator for HashMap<K, V, S, A> {
        #[ensures(self@ == result@)]
        fn into_iter(self) -> IntoIter<K, V, A>;
    }

    impl<'a, K: DeepModel, V, S, A: Allocator> IntoIterator for &'a HashMap<K, V, S, A> {
        #[ensures(self@ == result@)]
        fn into_iter(self) -> Iter<'a, K, V>;
    }

    impl<'a, K: DeepModel, V, S, A: Allocator> IntoIterator for &'a mut HashMap<K, V, S, A> {
        #[ensures(forall<k: K::DeepModelTy> (*self)@.contains(&k) == (^self)@.contains(&k))]
        #[ensures(forall<k: K::DeepModelTy> (*self)@.contains(&k) == result@.contains(&k))]
        #[ensures(forall<k: K::DeepModelTy> (*self)@.contains(&k) ==> (*self)@[k] == *result@[k] && (^self)@[k] == ^result@[k])]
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
    type ViewTy = FMap<K::DeepModelTy, V>;

    #[logic(opaque)]
    fn view(self) -> Self::ViewTy {
        dead
    }
}

#[cfg(feature = "nightly")]
impl<K: DeepModel, V, A: Allocator> IteratorSpec for IntoIter<K, V, A> {
    #[logic(open, prophetic, inline)]
    fn produces(self, visited: Seq<Self::Item>, o: Self) -> bool {
        // self@ equals the union of visited (viewed as a fmap) and o@
        pearlite! {
            self@.len() == visited.len() + o@.len()
            && (forall<k: K, v: V> visited.contains((k, v))
                ==> self@.lookup(k.deep_model()) == Some(v) && o@.lookup(k.deep_model()) == None)
            && (forall<k: K::DeepModelTy, v: V> o@.lookup(k) == Some(v)
                ==> self@.lookup(k) == Some(v) && !exists<k2: K, v2: V> k2.deep_model() == k && visited.contains((k2, v2)))
            && (forall<k: K::DeepModelTy, v: V> self@.lookup(k) == Some(v)
                ==> (exists<k1: K> k1.deep_model() == k && visited.contains((k1, v))) || o@.lookup(k) == Some(v))
            && (forall<i1, i2>
                0 <= i1 && i1 < visited.len() && 0 <= i2 && i2 < visited.len()
                && visited[i1].0.deep_model() == visited[i2].0.deep_model()
                ==> i1 == i2)
        }
    }

    #[logic(open, prophetic)]
    fn completed(&mut self) -> bool {
        pearlite! { resolve(self) && self@.is_empty() }
    }

    #[logic(law)]
    #[ensures(self.produces(Seq::empty(), self))]
    fn produces_refl(self) {}

    #[logic(law)]
    #[requires(a.produces(ab, b))]
    #[requires(b.produces(bc, c))]
    #[ensures(a.produces(ab.concat(bc), c))]
    fn produces_trans(a: Self, ab: Seq<Self::Item>, b: Self, bc: Seq<Self::Item>, c: Self) {
        proof_assert! { forall<i> 0 <= i && i < bc.len() ==> bc[i] == ab.concat(bc)[ab.len() + i] }
    }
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
    #[requires(Self::size_hint.postcondition((self,), r))]
    #[ensures(r.1 == Some(r.0))]
    #[allow(unused_variables)]
    fn size_hint_exact(&self, r: (usize, Option<usize>)) {}
}

impl<'a, K: DeepModel, V> View for Iter<'a, K, V> {
    type ViewTy = FMap<K::DeepModelTy, V>;

    #[logic(opaque)]
    fn view(self) -> Self::ViewTy {
        dead
    }
}

impl<'a, K: DeepModel, V> IteratorSpec for Iter<'a, K, V> {
    #[logic(open, prophetic, inline)]
    fn produces(self, visited: Seq<Self::Item>, o: Self) -> bool {
        // `self@` equals the union of `visited` (viewed as a finite map) and `o@`
        pearlite! {
            self@.len() == visited.len() + o@.len()
            && (forall<k: K, v: V> visited.contains((&k, &v))
                ==> self@.lookup(k.deep_model()) == Some(v) && o@.lookup(k.deep_model()) == None)
            && (forall<k: K::DeepModelTy, v: V> o@.lookup(k) == Some(v)
                ==> self@.lookup(k) == Some(v) && !exists<k2: &K, v2: &V> k2.deep_model() == k && visited.contains((k2, v2)))
            && (forall<k: K::DeepModelTy, v: V> self@.lookup(k) == Some(v)
                ==> (exists<k2: &K> k2.deep_model() == k && visited.contains((k2, &v))) || o@.lookup(k) == Some(v))
            && (forall<i1, i2>
                0 <= i1 && i1 < visited.len() && 0 <= i2 && i2 < visited.len()
                && visited[i1].0.deep_model() == visited[i2].0.deep_model()
                ==> i1 == i2)
        }
    }

    #[logic(open, prophetic)]
    fn completed(&mut self) -> bool {
        pearlite! { resolve(self) && self@.is_empty() }
    }

    #[logic(law)]
    #[ensures(self.produces(Seq::empty(), self))]
    fn produces_refl(self) {}

    #[logic(law)]
    #[requires(a.produces(ab, b))]
    #[requires(b.produces(bc, c))]
    #[ensures(a.produces(ab.concat(bc), c))]
    fn produces_trans(a: Self, ab: Seq<Self::Item>, b: Self, bc: Seq<Self::Item>, c: Self) {
        proof_assert! { forall<i> 0 <= i && i < bc.len() ==> bc[i] == ab.concat(bc)[ab.len() + i] }
    }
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
    #[requires(Self::size_hint.postcondition((self,), r))]
    #[ensures(r.1 == Some(r.0))]
    #[allow(unused_variables)]
    fn size_hint_exact(&self, r: (usize, Option<usize>)) {}
}

impl<'a, K: DeepModel, V> View for IterMut<'a, K, V> {
    type ViewTy = FMap<K::DeepModelTy, &'a mut V>;

    #[logic(opaque)]
    fn view(self) -> Self::ViewTy {
        dead
    }
}

impl<'a, K: DeepModel, V> IteratorSpec for IterMut<'a, K, V> {
    #[logic(open, prophetic, inline)]
    fn produces(self, visited: Seq<Self::Item>, o: Self) -> bool {
        // self@ equals the union of visited (viewed as a fmap) and o@
        pearlite! {
            self@.len() == visited.len() + o@.len()
            && (forall<k: K, v: &mut V> visited.contains((&k, v))
                ==> self@.lookup(k.deep_model()) == Some(v) && o@.lookup(k.deep_model()) == None)
            && (forall<k: K::DeepModelTy, v: &mut V> o@.lookup(k) == Some(v)
                ==> self@.lookup(k) == Some(v) && !exists<k2: &K, v2: &mut V> k2.deep_model() == k && visited.contains((k2, v2)))
            && (forall<k: K::DeepModelTy, v: &mut V> self@.lookup(k) == Some(v)
                ==> (exists<k1: &K> k1.deep_model() == k && visited.contains((k1, v))) || o@.lookup(k) == Some(v))
            && (forall<i1, i2>
                0 <= i1 && i1 < visited.len() && 0 <= i2 && i2 < visited.len()
                && visited[i1].0.deep_model() == visited[i2].0.deep_model()
                ==> i1 == i2)
        }
    }

    #[logic(open, prophetic)]
    fn completed(&mut self) -> bool {
        pearlite! { resolve(self) && self@.is_empty() }
    }

    #[logic(law)]
    #[ensures(self.produces(Seq::empty(), self))]
    fn produces_refl(self) {}

    #[logic(law)]
    #[requires(a.produces(ab, b))]
    #[requires(b.produces(bc, c))]
    #[ensures(a.produces(ab.concat(bc), c))]
    fn produces_trans(a: Self, ab: Seq<Self::Item>, b: Self, bc: Seq<Self::Item>, c: Self) {
        proof_assert! { forall<i> 0 <= i && i < bc.len() ==> bc[i] == ab.concat(bc)[ab.len() + i] }
    }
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
    #[requires(Self::size_hint.postcondition((self,), r))]
    #[ensures(r.1 == Some(r.0))]
    #[allow(unused_variables)]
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
        type ViewTy = FMap<K::DeepModelTy, V>;
    }
    impl<K: DeepModel, V> IteratorSpec for IntoIter<K, V> {}
    impl<K: DeepModel, V> ExactSizeIteratorSpec for IntoIter<K, V> {}
}

#[cfg(feature = "nightly")]
use crate::std::iter::ExactSizeIteratorSpec;
#[cfg(creusot)]
use crate::{invariant::inv, resolve::structural_resolve, std::slice::SliceIndexSpec};
use crate::{logic::ops::IndexLogic, prelude::*};
#[cfg(feature = "nightly")]
use std::alloc::Allocator;
#[cfg(creusot)]
use std::ops::{Deref, DerefMut, Index, IndexMut};
use std::vec::*;

#[cfg(feature = "nightly")]
impl<T, A: Allocator> View for Vec<T, A> {
    type ViewTy = Seq<T>;

    #[trusted]
    #[logic(opaque)]
    #[ensures(result.len() <= usize::MAX@)]
    fn view(self) -> Seq<T> {
        dead
    }
}

#[cfg(feature = "nightly")]
impl<T: DeepModel, A: Allocator> DeepModel for Vec<T, A> {
    type DeepModelTy = Seq<T::DeepModelTy>;

    #[trusted]
    #[logic(opaque)]
    #[ensures(self.view().len() == result.len())]
    #[ensures(forall<i> 0 <= i && i < self.view().len()
              ==> result[i] == self[i].deep_model())]
    fn deep_model(self) -> Self::DeepModelTy {
        dead
    }
}

#[cfg(feature = "nightly")]
impl<T, A: Allocator> IndexLogic<Int> for Vec<T, A> {
    type Item = T;

    #[logic(open, inline)]
    fn index_logic(self, ix: Int) -> Self::Item {
        pearlite! { self@[ix] }
    }
}

#[cfg(feature = "nightly")]
impl<T, A: Allocator> IndexLogic<usize> for Vec<T, A> {
    type Item = T;

    #[logic(open, inline)]
    fn index_logic(self, ix: usize) -> Self::Item {
        pearlite! { self@[ix@] }
    }
}

/// Dummy impls that don't use the unstable trait Allocator
#[cfg(not(feature = "nightly"))]
impl<T> IndexLogic<Int> for Vec<T> {
    type Item = T;
}

#[cfg(not(feature = "nightly"))]
impl<T> IndexLogic<usize> for Vec<T> {
    type Item = T;
}

#[cfg(feature = "nightly")]
impl<T, A: Allocator> Resolve for Vec<T, A> {
    #[logic(open, prophetic, inline)]
    #[creusot::trusted_trivial_if_param_trivial]
    fn resolve(self) -> bool {
        pearlite! { forall<i> 0 <= i && i < self@.len() ==> resolve(self[i]) }
    }

    #[trusted]
    #[logic(prophetic)]
    #[requires(structural_resolve(self))]
    #[ensures(self.resolve())]
    fn resolve_coherence(self) {}
}

#[cfg(feature = "nightly")]
impl<T, A: Allocator> Invariant for Vec<T, A> {
    #[logic(open, prophetic)]
    #[creusot::trusted_trivial_if_param_trivial]
    fn invariant(self) -> bool {
        pearlite! { inv(self@) }
    }
}

extern_spec! {
    mod std {
        mod vec {
            // One of the elements may be `elem` (rather than the result of `clone`) but we don't specify which.
            #[ensures(result@.len() == n@)]
            #[ensures(forall<i> 0 <= i && i < n@ ==> result[i] == elem || T::clone.postcondition((&elem,), result[i]))]
            fn from_elem<T: Clone>(elem: T, n: usize) -> Vec<T>;
        }
    }

    impl<T> Vec<T> {
        #[check(ghost)]
        #[ensures(result@.len() == 0)]
        fn new() -> Vec<T>;

        #[check(terminates)] // can OOM
        #[ensures(result@.len() == 0)]
        fn with_capacity(capacity: usize) -> Vec<T>;
    }

    impl<T, A: Allocator> Vec<T, A> {
        #[check(ghost)]
        #[ensures(result@ == self@.len())]
        fn len(&self) -> usize;

        #[check(terminates)] // can OOM
        #[ensures((^self)@ == self@.snoc(v))]
        fn push(&mut self, v: T);

        #[check(ghost)]
        #[ensures(match result {
            Some(t) =>
                (^self)@ == self@.subsequence(0, self@.len() - 1) &&
                self@ == (^self)@.snoc(t),
            None => *self == ^self && self@.len() == 0
        })]
        fn pop(&mut self) -> Option<T>;

        #[check(ghost)]
        #[requires(ix@ < self@.len())]
        #[ensures(result == self[ix@])]
        #[ensures((^self)@ == self@.subsequence(0, ix@).concat(self@.subsequence(ix@ + 1, self@.len())))]
        #[ensures((^self)@.len() == self@.len() - 1)]
        fn remove(&mut self, ix: usize) -> T;

        #[check(terminates)] // can OOM
        #[requires(index@ <= self@.len())]
        #[ensures((^self)@.len() == self@.len() + 1)]
        #[ensures(forall<i> 0 <= i && i < index@ ==> (^self)[i] == self[i])]
        #[ensures((^self)[index@] == element)]
        #[ensures(forall<i> index@ < i && i < (^self)@.len() ==> (^self)[i] == self[i - 1])]
        fn insert(&mut self, index: usize, element: T);

        #[check(ghost)]
        #[ensures(result@ >= self@.len())]
        fn capacity(&self) -> usize;

        #[check(terminates)] // can OOM
        #[ensures((^self)@ == self@)]
        fn reserve(&mut self, additional: usize);

        #[check(terminates)] // can OOM
        #[ensures((^self)@ == self@)]
        fn reserve_exact(&mut self, additional: usize);

        #[check(ghost)]
        #[ensures((^self)@ == self@)]
        fn shrink_to_fit(&mut self);

        #[check(ghost)]
        #[ensures((^self)@ == self@)]
        fn shrink_to(&mut self, min_capacity: usize);

        #[check(ghost)]
        #[ensures((^self)@ == if len@ < self@.len() { (*self)@[..len@] } else { self@ })]
        fn truncate(&mut self, len: usize);

        #[check(ghost)]
        #[ensures((^self)@.len() == 0)]
        fn clear(&mut self);

        #[check(ghost)]
        #[ensures(result == (self@.len() == 0))]
        fn is_empty(&self) -> bool;

        #[check(ghost)]
        #[ensures(result@ == self@)]
        fn into_boxed_slice(self) -> Box<[T], A>;
    }

    impl<T, A: Allocator> Extend<T> for Vec<T, A> {
        #[requires(I::into_iter.precondition((iter,)))]
        #[ensures(exists<start_: I::IntoIter, done: &mut I::IntoIter, prod: Seq<T>>
            inv(start_) && inv(done) && inv(prod) &&
            I::into_iter.postcondition((iter,), start_) &&
            done.completed() && start_.produces(prod, *done) && (^self)@ == self@.concat(prod)
        )]
        fn extend<I: IntoIterator<Item = T, IntoIter: IteratorSpec>>(&mut self, iter: I);
    }

    impl<T, I: SliceIndexSpec<[T]>, A: Allocator> IndexMut<I> for Vec<T, A> {
        #[check(ghost)]
        #[requires(ix.in_bounds(self@))]
        #[ensures(ix.has_value(self@, *result))]
        #[ensures(ix.has_value((^self)@, ^result))]
        #[ensures(ix.resolve_elswhere(self@, (^self)@))]
        #[ensures((^self)@.len() == self@.len())]
        fn index_mut(&mut self, ix: I) -> &mut <Vec<T, A> as Index<I>>::Output;
    }

    impl<T, I: SliceIndexSpec<[T]>, A: Allocator> Index<I> for Vec<T, A> {
        #[check(ghost)]
        #[requires(ix.in_bounds(self@))]
        #[ensures(ix.has_value(self@, *result))]
        fn index(&self, ix: I) -> & <Vec<T, A> as Index<I>>::Output;
    }

    impl<T, A: Allocator> Deref for Vec<T, A> {
        #[check(ghost)]
        #[ensures(result@ == self@)]
        fn deref(&self) -> &[T];
    }

    impl<T, A: Allocator> DerefMut for Vec<T, A> {
        #[check(ghost)]
        #[ensures(result@ == self@)]
        #[ensures((^self)@.len() == (*self)@.len())]
        #[ensures((^result)@ == (^self)@)]
        fn deref_mut(&mut self) -> &mut [T];
    }

    impl<T, A: Allocator> IntoIterator for Vec<T, A> {
        #[check(ghost)]
        #[ensures(self@ == result@)]
        fn into_iter(self) -> IntoIter<T, A>;
    }

    impl<'a, T, A: Allocator> IntoIterator for &'a Vec<T, A> {
        #[check(ghost)]
        #[ensures(self@ == result@@)]
        fn into_iter(self) -> core::slice::Iter<'a, T>;
    }

    impl<'a, T, A: Allocator> IntoIterator for &'a mut Vec<T, A> {
        #[check(ghost)]
        #[ensures(self@ == result@@)]
        #[ensures((^self)@ == (^result@)@)]
        fn into_iter(self) -> core::slice::IterMut<'a, T>;
    }

    impl<T> Default for Vec<T> {
        #[check(ghost)]
        #[ensures(result@ == Seq::empty())]
        fn default() -> Vec<T>;
    }

    impl<T: Clone, A: Allocator + Clone> Clone for Vec<T, A> {
        #[check(terminates)]
        #[ensures(self@.len() == result@.len())]
        #[ensures(forall<i> 0 <= i && i < self@.len() ==>
            T::clone.postcondition((&self@[i],), result@[i]))]
        fn clone(&self) -> Vec<T, A>;
    }

    impl<T> FromIterator<T> for Vec<T> {
        #[requires(I::into_iter.precondition((iter,)))]
        #[ensures(exists<into_iter: I::IntoIter, done: &mut I::IntoIter>
            I::into_iter.postcondition((iter,), into_iter) &&
            into_iter.produces(result@, *done) && done.completed() && resolve(^done))]
        fn from_iter<I: IntoIterator<Item = T, IntoIter: IteratorSpec>>(iter: I) -> Self;
    }
}

#[cfg(feature = "nightly")]
impl<T, A: Allocator> View for IntoIter<T, A> {
    type ViewTy = Seq<T>;

    #[logic(opaque)]
    fn view(self) -> Self::ViewTy {
        dead
    }
}

#[cfg(feature = "nightly")]
impl<T, A: Allocator> Resolve for IntoIter<T, A> {
    #[logic(open, prophetic, inline)]
    fn resolve(self) -> bool {
        pearlite! { forall<i> 0 <= i && i < self@.len() ==> resolve(self@[i]) }
    }

    #[trusted]
    #[logic(prophetic)]
    #[requires(structural_resolve(self))]
    #[ensures(self.resolve())]
    fn resolve_coherence(self) {}
}

#[cfg(feature = "nightly")]
impl<T, A: Allocator> IteratorSpec for IntoIter<T, A> {
    #[logic(open, prophetic)]
    fn completed(&mut self) -> bool {
        pearlite! { resolve(self) && self@ == Seq::empty() }
    }

    #[logic(open)]
    fn produces(self, visited: Seq<T>, rhs: Self) -> bool {
        pearlite! {
            self@ == visited.concat(rhs@)
        }
    }

    #[logic(law)]
    #[ensures(self.produces(Seq::empty(), self))]
    fn produces_refl(self) {
        let _ = Seq::<T>::concat_empty;
    }

    #[logic(law)]
    #[requires(a.produces(ab, b))]
    #[requires(b.produces(bc, c))]
    #[ensures(a.produces(ab.concat(bc), c))]
    fn produces_trans(a: Self, ab: Seq<T>, b: Self, bc: Seq<T>, c: Self) {
        let _ = Seq::<T>::concat_assoc;
    }
}

extern_spec! {
    impl<T, A: Allocator> Iterator for IntoIter<T, A> {
        #[ensures(result.0@ == self@.len())]
        #[ensures(result.1 == Some(result.0))]
        fn size_hint(&self) -> (usize, Option<usize>);
    }
}

#[cfg(feature = "nightly")]
impl<T, A: Allocator> ExactSizeIteratorSpec for IntoIter<T, A> {
    #[logic(law)]
    #[requires(Self::size_hint.postcondition((self,), r))]
    #[ensures(r.1 == Some(r.0))]
    #[allow(unused_variables)]
    fn size_hint_exact(&self, r: (usize, Option<usize>)) {}
}

#[cfg(feature = "nightly")]
impl<T, A: Allocator> DoubleEndedIteratorSpec for IntoIter<T, A> {
    #[logic(open)]
    fn produces_back(self, visited: Seq<T>, rhs: Self) -> bool {
        pearlite! {
            self@ == rhs@.concat(visited.reverse())
        }
    }

    #[logic(open, prophetic)]
    fn completed_back(&mut self) -> bool {
        self.completed()
    }

    #[logic(law)]
    #[ensures(self.produces_back(Seq::empty(), self))]
    fn produces_back_refl(self) {
        let _ = Seq::<T>::reverse_empty();
        let _ = Seq::<T>::concat_empty;
    }

    #[logic(law)]
    #[requires(a.produces_back(ab, b))]
    #[requires(b.produces_back(bc, c))]
    #[ensures(a.produces_back(ab.concat(bc), c))]
    fn produces_back_trans(a: Self, ab: Seq<T>, b: Self, bc: Seq<T>, c: Self) {
        let _ = ab.reverse_concat(bc);
        let _ = Seq::<T>::concat_assoc;
    }

    #[logic(law)]
    #[requires(Self::size_hint.postcondition((self,), r))]
    #[ensures(forall<s: Seq<Self::Item>, i: &mut Self>
        self.produces_back(s, *i) && i.completed_back() ==> r.0@ <= s.len())]
    #[ensures(match r.1 {
        Some(r) => {
            forall<s: Seq<Self::Item>, i: Self> self.produces_back(s, i) ==> s.len() <= r@
        }
        None => true
    })]
    fn size_hint_back_spec(&self, r: (usize, Option<usize>)) {}
}

/// Dummy impls that don't use the unstable trait Allocator
#[cfg(not(feature = "nightly"))]
mod impls {
    use crate::{prelude::*, std::iter::ExactSizeIteratorSpec};
    use std::vec::*;

    impl<T> View for Vec<T> {
        type ViewTy = Seq<T>;
    }

    impl<T: DeepModel> DeepModel for Vec<T> {
        type DeepModelTy = Seq<T::DeepModelTy>;
    }
    impl<T> Resolve for Vec<T> {}
    impl<T> Invariant for Vec<T> {}
    impl<T> View for IntoIter<T> {
        type ViewTy = Seq<T>;
    }
    impl<T> Resolve for IntoIter<T> {}
    impl<T> IteratorSpec for IntoIter<T> {}
    impl<T> ExactSizeIteratorSpec for IntoIter<T> {}
}

/// Creusot-friendly replacement of `vec!`
///
/// The std vec macro uses special magic to construct the array argument
/// to `Box::new` directly on the heap. Because the generated MIR is hard
/// to translate, we provide a custom `vec!` macro which does not do this.
#[macro_export]
macro_rules! vec {
    () => (
        ::std::vec::Vec::new()
    );
    ($elem:expr; $n:expr) => (
        ::std::vec::from_elem($elem, $n)
    );
    ($($x:expr),*) => (
        <[_]>::into_vec(::std::boxed::Box::new([$($x),*]))
    );
    ($($x:expr,)*) => (vec![$($x),*])
}
pub use vec;

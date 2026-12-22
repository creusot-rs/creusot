use crate::{
    prelude::*,
    std::iter::{ExactSizeIteratorSpec, Fuse},
};
use core::iter::FusedIterator;

impl<I: Iterator> View for Fuse<I> {
    type ViewTy = Option<I>;

    #[logic(opaque)]
    fn view(self) -> Option<I> {
        dead
    }
}

impl<I: Iterator> Invariant for Fuse<I> {
    #[logic(prophetic, open, inline)]
    fn invariant(self) -> bool {
        inv(self.view())
    }
}

impl<I: IteratorSpec> IteratorSpec for Fuse<I> {
    #[logic(open, prophetic)]
    fn completed(&mut self) -> bool {
        pearlite! {
            self@ == None && (^self)@ == None
                || exists<it:&mut I> it.completed() && self@ == Some(*it)
                    && ((^self)@ == None || (^self)@ == Some(^it) && is_fused::<I>())
        }
    }

    #[logic(open, prophetic)]
    fn produces(self, prod: Seq<Self::Item>, other: Self) -> bool {
        pearlite! {
            match self@ {
                None => prod.is_empty() && other@ == self@,
                Some(i) => match other@ {
                    Some(i2) => i.produces(prod, i2),
                    None => false,
                },
            }
        }
    }

    #[logic(law)]
    fn produces_refl(self) {}

    #[logic(law)]
    fn produces_trans(a: Self, ab: Seq<Self::Item>, b: Self, bc: Seq<Self::Item>, c: Self) {}
}

/// Boolean for whether `I` implements `FusedIterator`
///
/// We cannot actually define it, but we emulate it with this
/// opaque definition and the axiom [`is_fused_true`]
/// that equates it with `true` when we can resolve `I: FusedIterator`.
///
/// If `I` doesn't implement `FusedIterator`, then you can
/// declare an axiom to equate this with `false`.
///
/// It is unsound to equate this boolean with `false` if it implements
/// `FusedIterator`, and vice versa.
#[logic(opaque)]
pub fn is_fused<I: Iterator>() -> bool {
    dead
}

/// [`is_fused::<I>()`] is `true`
#[trusted]
#[logic]
#[ensures(is_fused::<I>())]
pub fn is_fused_true<I: FusedIterator>() {}

/// Fusable iterators
///
/// While [`Iterator::fuse`] can be instantiated with any `I: Iterator`,
/// you must implement this trait to reason about its result (via [`FusedIteratorSpec::fused`]).
///
/// # Implementation for fused iterators
///
/// If `I: FusedIterator`, you must prove the law [`FusableIteratorSpec::fusable`],
/// which says exactly that the iterator is fused.
///
/// # Implementation for non-fused iterators
///
/// Otherwise, if `I: !FusedIterator`, you can declare an
/// axiom that [`is_fused::<I>()`] is `false`,
/// then importing that axiom makes the law [`FusableIteratorSpec::fusable`] trivial.
///
/// ```rust
/// # use creusot_std::{prelude::*, std::iter::{FusableIteratorSpec, IteratorSpec}};
/// # #[cfg(creusot)]
/// # use creusot_std::std::iter::is_fused;
/// #
/// # impl Iterator for MyNonFusedIterator {
/// #     type Item = ();
/// #     fn next(&mut self) -> Option<()> { None }
/// # }
/// # impl IteratorSpec for MyNonFusedIterator {
/// #     #[logic(open, prophetic)]
/// #     fn produces(self, visited: Seq<()>, o: Self) -> bool { pearlite! { visited.is_empty() } }
/// #     #[logic(open, prophetic)]
/// #     fn completed(&mut self) -> bool { true }
/// #     #[logic(law)]
/// #     fn produces_refl(self) {}
/// #     #[logic(law)]
/// #     fn produces_trans(a: Self, ab: Seq<()>, b: Self, bc: Seq<()>, c: Self) {}
/// # }
/// #
/// struct MyNonFusedIterator;
///
/// // Promise that `MyNonFusedIterator` does not implement `FusedIterator`
/// #[trusted]
/// #[logic]
/// #[ensures(!is_fused::<MyNonFusedIterator>())]
/// fn my_iterator_is_nonfused() { dead }
///
/// // Trait with trivial law
/// impl FusableIteratorSpec for MyNonFusedIterator {
///     #[logic(law)]
///     fn fusable(&mut self, _: Seq<Self::Item>, _: Self) {
///         pearlite! { my_iterator_is_nonfused() }
///     }
/// }
/// ```
pub trait FusableIteratorSpec: IteratorSpec + Sized {
    #[logic(law)]
    #[requires(is_fused::<Self>())]
    #[requires(self.completed())]
    #[requires((^self).produces(steps, next))]
    #[ensures(steps.is_empty())]
    fn fusable(&mut self, steps: Seq<Self::Item>, next: Self);
}

impl<I: FusableIteratorSpec> FusableIteratorSpec for Fuse<I> {
    #[logic(law)]
    fn fusable(&mut self, steps: Seq<Self::Item>, next: Self) {
        let _ = I::fusable;
    }
}

/// Fused iterators
///
/// This trait provides the law for `FusedIterator`.
///
/// See `FusableIteratorSpec` for details on implementing this.
pub trait FusedIteratorSpec: FusedIterator + FusableIteratorSpec {
    #[logic(law, sealed)]
    #[requires(self.completed())]
    #[requires((^self).produces(steps, next))]
    #[ensures(steps.is_empty())]
    fn fused(&mut self, steps: Seq<Self::Item>, next: Self) {
        // This law is derived once for all from the supertraits.
        is_fused_true::<Self>();
        self.fusable(steps, next);
    }
}

impl<I: FusedIterator + FusableIteratorSpec> FusedIteratorSpec for I {}

/// Implement [`FusableIteratorSpec`] for iterators of the standard library.
///
/// Each entry is `[generics] Type => Inner, ...;`, where the optional
/// `=> Inner, ...` lists inner iterators whose [`FusedIteratorSpec::fused`]
/// law is needed to prove the law of `Type`.
///
/// - Iterators that are always fused (`[T] Once<T>;`) prove the law from
///   their own `completed` and `produces`.
/// - Adapters that std makes `FusedIterator` when their inner iterators are
///   (`[I: FusedIteratorSpec, B, F: FnMut(I::Item) -> B] Map<I, F> => I;`)
///   require `FusedIteratorSpec` for those inner iterators.
macro_rules! impl_fusable {
    ($(
        $(#[$attr:meta])*
        [$($gen:tt)*] $ty:ty $(=> $($inner:ty),+)?;
    )*) => {
        $(
            $(#[$attr])*
            impl<$($gen)*> FusableIteratorSpec for $ty {
                #[logic(law)]
                fn fusable(&mut self, steps: Seq<Self::Item>, next: Self) {
                    $($(let _ = <$inner as FusedIteratorSpec>::fused;)+)?
                }
            }
        )*
    };
}

impl_fusable! {
    // Iterators that are always fused
    [T] core::iter::Empty<T>;
    [T] core::iter::Once<T>;
    [T: Clone] core::iter::Repeat<T>;
    ['a, T] core::slice::Iter<'a, T>;
    ['a, T] core::slice::IterMut<'a, T>;
    [T, const N: usize] core::array::IntoIter<T, N>;
    [T] core::option::IntoIter<T>;
    ['a, T] core::option::Iter<'a, T>;
    ['a, T] core::option::IterMut<'a, T>;
    #[cfg(feature = "nightly")]
    [Idx: crate::std::iter::StepSpec] core::ops::Range<Idx>;
    #[cfg(feature = "nightly")]
    [Idx: crate::std::iter::StepSpec] core::ops::RangeInclusive<Idx>;

    #[cfg(all(feature = "std", feature = "nightly"))]
    [T, A: core::alloc::Allocator] std::vec::IntoIter<T, A>;
    #[cfg(feature = "std")]
    ['a, T] std::collections::vec_deque::Iter<'a, T>;
    #[cfg(all(feature = "std", feature = "nightly"))]
    [K: DeepModel, V, A: core::alloc::Allocator] std::collections::hash_map::IntoIter<K, V, A>;
    #[cfg(feature = "std")]
    ['a, K: DeepModel, V] std::collections::hash_map::Iter<'a, K, V>;
    #[cfg(feature = "std")]
    ['a, K: DeepModel, V] std::collections::hash_map::IterMut<'a, K, V>;
    #[cfg(all(feature = "std", feature = "nightly"))]
    [T: DeepModel, A: core::alloc::Allocator] std::collections::hash_set::IntoIter<T, A>;
    #[cfg(feature = "std")]
    ['a, T: DeepModel] std::collections::hash_set::Iter<'a, T>;
    #[cfg(feature = "std")]
    ['a, T: Eq + core::hash::Hash + DeepModel, S: core::hash::BuildHasher]
        std::collections::hash_set::Intersection<'a, T, S>;
    #[cfg(feature = "std")]
    ['a, T: Eq + core::hash::Hash + DeepModel, S: core::hash::BuildHasher]
        std::collections::hash_set::Difference<'a, T, S>;

    // Adapters that are fused if their inner iterators are
    [I: FusedIteratorSpec, B, F: FnMut(I::Item) -> B] core::iter::Map<I, F> => I;
    [I: FusedIteratorSpec, F: FnMut(&I::Item) -> bool] core::iter::Filter<I, F> => I;
    [I: FusedIteratorSpec, B, F: FnMut(I::Item) -> Option<B>] core::iter::FilterMap<I, F> => I;
    [I: FusedIteratorSpec] core::iter::Enumerate<I> => I;
    [I: FusedIteratorSpec] core::iter::Skip<I> => I;
    [I: FusedIteratorSpec] core::iter::Take<I> => I;
    ['a, I: FusedIteratorSpec<Item = &'a T>, T: Copy + 'a] core::iter::Copied<I> => I;
    ['a, I: FusedIteratorSpec<Item = &'a T>, T: Clone + 'a] core::iter::Cloned<I> => I;
    [A: FusedIteratorSpec, B: FusedIteratorSpec<Item = A::Item>] core::iter::Chain<A, B> => A, B;
    [A: FusedIteratorSpec, B: FusedIteratorSpec] core::iter::Zip<A, B> => A, B;

    // Creusot's own iterators
    [T] crate::logic::seq::Iter<T>;
    [K, V] crate::logic::fmap::Iter<K, V>;
    [I: FusedIteratorSpec, B, F: FnMut(I::Item, Snapshot<Seq<I::Item>>) -> B] crate::std::iter::MapInv<I, F> => I;
}

// Without the `nightly` feature, the iterator traits are only implemented for
// these instances, which do not mention the unstable traits `Step` and `Allocator`.
#[cfg(not(feature = "nightly"))]
macro_rules! impl_fusable_range {
    ($($ty:ty),+) => {
        impl_fusable! { $([] core::ops::Range<$ty>; [] core::ops::RangeInclusive<$ty>;)+ }
    };
}
#[cfg(not(feature = "nightly"))]
impl_fusable_range! { char, i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, u128, usize }

#[cfg(all(feature = "std", not(feature = "nightly")))]
impl_fusable! {
    [T] std::vec::IntoIter<T>;
    [K: DeepModel, V] std::collections::hash_map::IntoIter<K, V>;
    [T: DeepModel] std::collections::hash_set::IntoIter<T>;
}

extern_spec! {
    impl<I: Iterator> Iterator for Fuse<I> {
        #[ensures(match self@ {
            Some(s) => I::size_hint.postcondition((&s,), result),
            None => result == (0usize, Some(0usize))
        })]
        fn size_hint(&self) -> (usize, Option<usize>);
    }
}

impl<I: ExactSizeIteratorSpec> ExactSizeIteratorSpec for Fuse<I> {
    #[logic(law)]
    fn size_hint_exact(&self, r: (usize, Option<usize>)) {
        let _ = I::size_hint_exact;
    }
}

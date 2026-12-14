#[cfg(creusot)]
use crate::mode::Mode;
use crate::prelude::*;
use core::iter::*;
#[cfg(creusot)]
use core::marker::Tuple;
#[cfg(feature = "nightly")]
use core::num::NonZero;

mod chain;
mod cloned;
mod copied;
mod empty;
mod enumerate;
mod filter;
mod filter_map;
mod fuse;
mod map;
mod map_inv;
mod once;
mod range;
mod repeat;
mod rev;
mod skip;
mod take;
mod zip;

pub use chain::ChainExt;
pub use cloned::ClonedExt;
pub use copied::CopiedExt;
pub use enumerate::EnumerateExt;
pub use filter::FilterExt;
pub use filter_map::FilterMapExt;
pub use fuse::FusedIteratorSpec;
pub use map::MapExt;
pub use map_inv::MapInv;
pub use rev::RevExt;
pub use skip::SkipExt;
pub use take::TakeExt;
pub use zip::ZipExt;

pub trait IteratorSpec: Iterator {
    #[logic(prophetic)]
    fn produces(self, visited: Seq<Self::Item>, o: Self) -> bool;

    #[logic(prophetic)]
    fn completed(&mut self) -> bool;

    #[logic(law, prophetic)]
    #[ensures(self.produces(Seq::empty(), self))]
    fn produces_refl(self);

    #[logic(law, prophetic)]
    #[requires(a.produces(ab, b))]
    #[requires(b.produces(bc, c))]
    #[ensures(a.produces(ab.concat(bc), c))]
    fn produces_trans(a: Self, ab: Seq<Self::Item>, b: Self, bc: Seq<Self::Item>, c: Self);

    #[check(ghost)]
    #[requires(forall<e, i2> self.produces(Seq::singleton(e), i2) && inv(e) ==>
        forall<mode: Mode> func.precondition((e, Snapshot::new(Seq::empty())), mode))]
    #[requires(MapInv::<Self, F>::reinitialize())]
    #[requires(MapInv::<Self, F>::preservation(self, func))]
    #[requires(modeless(func))]
    #[ensures(result == MapInv { iter: self, func, produced: Snapshot::new(Seq::empty())})]
    fn map_inv<B, F>(self, func: F) -> MapInv<Self, F>
    where
        Self: Sized,
        F: FnMut(Self::Item, Snapshot<Seq<Self::Item>>) -> B,
    {
        MapInv { iter: self, func, produced: snapshot! {Seq::empty()} }
    }
}

pub trait ExactSizeIteratorSpec: ExactSizeIterator + IteratorSpec {
    #[logic(law)]
    #[requires(exists<mode: Mode> Self::size_hint.postcondition((self,), r, mode))]
    #[ensures(r.1 == Some(r.0))]
    fn size_hint_exact(&self, r: (usize, Option<usize>));
}

extern_spec! {
    impl FromIterator<()> for () {
        #[requires(T::into_iter.precondition((iter,), mode!()))]
        #[ensures(exists<into_iter: T::IntoIter, prod: Seq<()>, done: &mut T::IntoIter>
            T::into_iter.postcondition((iter,), into_iter, mode!()) &&
            into_iter.produces(prod, *done) && done.completed() && resolve(^done))]
        fn from_iter<T: IntoIterator<Item = (), IntoIter: IteratorSpec>>(iter: T);
    }
}

pub trait DoubleEndedIteratorSpec: DoubleEndedIterator + IteratorSpec {
    #[logic(prophetic)]
    fn produces_back(self, visited: Seq<Self::Item>, o: Self) -> bool;

    #[logic(prophetic)]
    fn completed_back(&mut self) -> bool;

    #[logic(law, prophetic)]
    #[ensures(self.produces_back(Seq::empty(), self))]
    fn produces_back_refl(self);

    #[logic(law, prophetic)]
    #[requires(a.produces_back(ab, b))]
    #[requires(b.produces_back(bc, c))]
    #[ensures(a.produces_back(ab.concat(bc), c))]
    fn produces_back_trans(a: Self, ab: Seq<Self::Item>, b: Self, bc: Seq<Self::Item>, c: Self);

    #[logic(law)]
    #[requires(exists<mode: Mode> Self::size_hint.postcondition((self,), r, mode))]
    #[ensures(forall<s: Seq<Self::Item>, i: &mut Self>
        self.produces_back(s, *i) && i.completed_back() ==> r.0@ <= s.len())]
    #[ensures(match r.1 {
        Some(r) => {
            forall<s: Seq<Self::Item>, i: Self> self.produces_back(s, i) ==> s.len() <= r@
        }
        None => true
    })]
    fn size_hint_back_spec(&self, r: (usize, Option<usize>));
}

extern_spec! {
    mod core {
        mod iter {
            trait Iterator: IteratorSpec {
                #[ensures(match result {
                    None => self.completed(),
                    Some(v) => (*self).produces(Seq::singleton(v), ^self)
                })]
                fn next(&mut self) -> Option<Self::Item>;

                #[check(ghost)]
                #[ensures(result.iter() == self && result.n() == n)]
                fn skip(self, n: usize) -> Skip<Self>
                    where Self: Sized;

                #[check(ghost)]
                #[ensures(result.iter() == self && result.n() == n)]
                fn take(self, n: usize) -> Take<Self>
                    where Self: Sized;

                #[check(ghost)]
                #[requires(U::into_iter.precondition((other,), mode!()))]
                #[ensures(result.iter_a() == Some(self))]
                #[ensures(match result.iter_b() {
                    Some(b) => U::into_iter.postcondition((other,), b, mode!()),
                    None => false
                })]
                fn chain<U: IntoIterator<Item = Self::Item>>(self, other: U) -> Chain<Self, U::IntoIter>
                    where Self: Sized;

                #[check(ghost)]
                #[requires(modeless_clone::<T>())]
                #[ensures(result.iter() == self)]
                fn cloned<'a, T: 'a + Clone>(self) -> Cloned<Self>
                    where Self: Sized + Iterator<Item = &'a T>;

                #[check(ghost)]
                #[ensures(result.iter() == self)]
                fn copied<'a, T: 'a + Copy>(self) -> Copied<Self>
                    where Self: Sized + Iterator<Item = &'a T>;

                #[check(ghost)]
                #[requires(forall<mode: Mode, e, i2>
                    !mode.terminates() && self.produces(Seq::singleton(e), i2) && inv(e)
                    ==> f.precondition((e,), mode))]
                #[requires(map::reinitialize::<Self, B, F>())]
                #[requires(map::preservation::<Self, B, F>(self, f))]
                #[requires(modeless(f))]
                #[ensures(result.iter() == self && result.func() == f)]
                fn map<B, F: FnMut(Self::Item) -> B>(self, f: F) -> Map<Self, F>
                    where Self: Sized;

                #[check(ghost)]
                #[requires(filter::immutable(f))]
                #[requires(filter::no_precondition(f))]
                #[requires(filter::precise(f))]
                #[requires(modeless(f))]
                #[ensures(result.iter() == self && result.func() == f)]
                fn filter<P: for<'a> FnMut(&Self::Item) -> bool>(self, f: P) -> Filter<Self, P>
                    where Self: Sized;

                #[check(ghost)]
                #[requires(filter_map::immutable(f))]
                #[requires(filter_map::no_precondition(f))]
                #[requires(filter_map::precise(f))]
                #[requires(modeless(f))]
                #[ensures(result.iter() == self && result.func() == f)]
                fn filter_map<B, F: for<'a> FnMut(Self::Item) -> Option<B>>(self, f: F) -> FilterMap<Self, F>
                    where Self: Sized;

                #[check(ghost)]
                // These two requirements are here only to prove the absence of overflows
                #[requires(forall<i: &mut Self> i.completed() ==> (*i).produces(Seq::empty(), ^i))]
                #[requires(forall<s: Seq<Self::Item>, i: Self> self.produces(s, i) ==> s.len() < usize::MAX@)]
                #[ensures(result.iter() == self && result.n()@ == 0)]
                fn enumerate(self) -> Enumerate<Self>
                    where Self: Sized;

                #[check(ghost)]
                #[ensures(result@ == Some(self))]
                fn fuse(self) -> Fuse<Self>
                    where Self: Sized;

                #[check(ghost)]
                #[requires(U::into_iter.precondition((other,), mode!()))]
                #[ensures(result.iter_a() == self)]
                #[ensures(U::into_iter.postcondition((other,), result.iter_b(), mode!()))]
                fn zip<U: IntoIterator>(self, other: U) -> Zip<Self, U::IntoIter>
                    where Self: Sized;

                #[requires(B::from_iter.precondition((self,), mode!()))]
                #[ensures(B::from_iter.postcondition((self,), result, mode!()))]
                fn collect<B: FromIterator<Self::Item>>(self) -> B
                    where Self: Sized
                {
                    FromIterator::from_iter(self)
                }

                #[check(ghost)]
                #[ensures(result.iter() == self)]
                fn rev(self) -> Rev<Self>
                    where Self: Sized + DoubleEndedIteratorSpec;

                #[ensures(forall<s: Seq<Self::Item>, i: &mut Self>
                    self.produces(s, *i) && i.completed() ==> result.0@ <= s.len())]
                #[ensures(match result.1 {
                    Some(r) => {
                        forall<s: Seq<Self::Item>, i: Self> self.produces(s, i) ==> s.len() <= r@
                    }
                    None => true
                })]
                fn size_hint(&self) -> (usize, Option<usize>) {
                    (0, None)
                }
            }

            trait FromIterator<A>: Sized {
                #[requires(T::into_iter.precondition((iter,), mode!()))]
                fn from_iter<T>(iter: T) -> Self
                    where T: IntoIterator<Item = A>;
            }

            trait ExactSizeIterator: ExactSizeIteratorSpec {
                #[ensures(Self::size_hint.postcondition((self,), (result, Some(result)), mode!()))]
                fn len(&self) -> usize {
                    snapshot!(Self::size_hint_exact);
                    let (lower, upper) = self.size_hint();
                    assert_eq!(upper, Some(lower));
                    lower
                }

                #[ensures(exists<l> Self::size_hint.postcondition((self,), (l, Some(l)), mode!()) && result == (l == 0usize))]
                fn is_empty(&self) -> bool {
                    self.len() == 0
                }
            }

            #[check(ghost)]
            fn empty<T>() -> Empty<T>;

            #[check(ghost)]
            #[ensures(result@ == Some(value))]
            fn once<T>(value: T) -> Once<T>;

            #[check(ghost)]
            #[ensures(result@ == elt)]
            fn repeat<T: Clone>(elt: T) -> Repeat<T>;

            trait DoubleEndedIterator: DoubleEndedIteratorSpec {
                #[ensures(match result {
                    None => self.completed_back(),
                    Some(v) => (*self).produces_back(Seq::singleton(v), ^self)
                })]
                fn next_back(&mut self) -> Option<Self::Item>;
            }
        }
    }

    impl<I: Iterator> IntoIterator for I {
        #[check(ghost)]
        #[ensures(result == self)]
        fn into_iter(self) -> I;
    }
}

impl<I: IteratorSpec + ?Sized> IteratorSpec for &mut I {
    #[logic(open, prophetic)]
    fn produces(self, visited: Seq<Self::Item>, o: Self) -> bool {
        pearlite! { (*self).produces(visited, *o) && ^self == ^o }
    }

    #[logic(open, prophetic)]
    fn completed(&mut self) -> bool {
        pearlite! { (*self).completed() && ^*self == ^^self }
    }

    #[logic(law)]
    fn produces_refl(self) {}

    #[logic(law)]
    fn produces_trans(a: Self, ab: Seq<Self::Item>, b: Self, bc: Seq<Self::Item>, c: Self) {}
}

extern_spec! {
    impl<I: Iterator + ?Sized> Iterator for &mut I {
        #[ensures(I::size_hint.postcondition((&*self,), result, mode!()))]
        fn size_hint(&self) -> (usize, Option<usize>);
    }
}

impl<I: ExactSizeIteratorSpec + ?Sized> ExactSizeIteratorSpec for &mut I {
    #[logic(law)]
    fn size_hint_exact(&self, r: (usize, Option<usize>)) {
        (**self).size_hint_exact(r)
    }
}

#[cfg(feature = "nightly")]
pub trait StepSpec: Step + DeepModel<DeepModelTy: OrdLogic> {
    /// This is a relation rather than a function to support infinite iterators.
    #[logic]
    fn steps(self, count: Int, other: Self) -> bool;

    #[logic(law)]
    #[requires(a.deep_model() == b.deep_model())]
    #[ensures(a == b)]
    fn injective_deep_model(a: Self, b: Self);

    #[logic(law)]
    #[requires(self.steps(count1, other))]
    #[requires(self.steps(count2, other))]
    #[ensures(count1 == count2)]
    fn steps_unique(self, count1: Int, count2: Int, other: Self);

    #[logic(law)]
    #[ensures(self.steps(0, self))]
    fn steps_refl(self);

    #[logic(law)]
    #[requires(a.steps(ab, b))]
    #[ensures(b.steps(-ab, a))]
    fn steps_sym(a: Self, ab: Int, b: Self);

    #[logic(law)]
    #[requires(a.steps(ab, b))]
    #[requires(b.steps(bc, c))]
    #[ensures(a.steps(ab + bc, c))]
    fn steps_trans(a: Self, ab: Int, b: Self, bc: Int, c: Self);

    #[logic(law)]
    #[requires(self.steps(count, other))]
    #[ensures((self.deep_model() < other.deep_model()) == (0 < count))]
    fn steps_up(self, count: Int, other: Self);
}

#[cfg(feature = "nightly")]
macro_rules! step_spec_integer {
    ($($t:ty)*) => {
        $(impl StepSpec for $t {
            #[logic(open, inline)]
            fn steps(self, count: Int, other: Self) -> bool {
                pearlite! { self@ + count == other@ }
            }

            #[logic]
            fn injective_deep_model(_a: Self, _b: Self) {}

            #[logic]
            fn steps_unique(self, _count1: Int, _count2: Int, _other: Self) {}

            #[logic]
            fn steps_refl(self) {}

            #[logic]
            fn steps_sym(_a: Self, _ab: Int, _b: Self) {}

            #[logic]
            fn steps_trans(_a: Self, _ab: Int, _b: Self, _bc: Int, _c: Self) {}

            #[logic]
            fn steps_up(self, _count: Int, _other: Self) {}
        })*
    };
}

#[cfg(feature = "nightly")]
step_spec_integer! {
    NonZero<u8>
    NonZero<u16>
    NonZero<u32>
    NonZero<u64>
    NonZero<u128>
    NonZero<usize>
    i8
    i16
    i32
    i64
    i128
    isize
    u8
    u16
    u32
    u64
    u128
    usize
}

#[cfg(feature = "nightly")]
impl StepSpec for char {
    #[logic(open, inline)]
    fn steps(self, count: Int, other: Self) -> bool {
        pearlite! {
            (self@ < 0xD800 && other@ < 0xD800 || self@ >= 0xE000 && other@ >= 0xE000 ==> self@ + count == other@)
            && (self@ < 0xD800 && 0xE000 <= other@ ==> self@ + count + 0x800 == other@)
            && (other@ < 0xD800 && 0xE000 <= self@ ==> self@ + count - 0x800 == other@)
        }
    }

    #[logic]
    fn injective_deep_model(_a: Self, _b: Self) {}

    #[logic]
    fn steps_unique(self, _count1: Int, _count2: Int, _other: Self) {}

    #[logic]
    fn steps_refl(self) {}

    #[logic]
    fn steps_sym(_a: Self, _ab: Int, _b: Self) {}

    #[logic]
    fn steps_trans(_a: Self, _ab: Int, _b: Self, _bc: Int, _c: Self) {}

    #[logic]
    fn steps_up(self, _count: Int, _other: Self) {}
}

extern_spec! {
    mod core {
        mod iter {
            trait Step: StepSpec {
                #[ensures(forall<count: usize> start.steps(count@, *end) == (result.1 == Some(count)))]
                #[ensures(result.1 != None ==> result.1 == Some(result.0))]
                #[ensures(start.deep_model() <= end.deep_model() && (forall<count: usize> !start.steps(count@, *end))
                    ==> result == (usize::MAX, None))]
                #[ensures(start.deep_model() > end.deep_model() ==> result == (0usize, None))]
                fn steps_between(start: &Self, end: &Self) -> (usize, Option<usize>);

                #[ensures(match result {
                    None => forall<end> !start.steps(count@, end),
                    Some(end) => start.steps(count@, end),
                })]
                fn forward_checked(start: Self, count: usize) -> Option<Self>;

                #[ensures(result.1 == start.steps(count@, result.0))]
                fn forward_overflowing(start: Self, count: usize) -> (Self, bool);

                #[ensures(match result {
                    None => forall<end> !start.steps(-count@, end),
                    Some(end) => start.steps(-count@, end),
                })]
                fn backward_checked(start: Self, count: usize) -> Option<Self>;

                #[ensures(result.1 == start.steps(-count@, result.0))]
                fn backward_overflowing(start: Self, count: usize) -> (Self, bool);

                #[requires(exists<r> start.steps(count@, r))]
                #[ensures(start.steps(count@, result))]
                fn forward(start: Self, count: usize) -> Self;

                #[requires(exists<r> start.steps(-count@, r))]
                #[ensures(start.steps(-count@, result))]
                fn backward(start: Self, count: usize) -> Self;

                #[requires(exists<r> start.steps(count@, r))]
                #[ensures(start.steps(count@, result))]
                unsafe fn forward_unchecked(start: Self, count: usize) -> Self;

                #[requires(exists<r> start.steps(-count@, r))]
                #[ensures(start.steps(-count@, result))]
                unsafe fn backward_unchecked(start: Self, count: usize) -> Self;
            }
        }
    }
}

/// Requirement for iterators that contain closures (`map`, `filter`, etc.):
/// the postcondition should (mostly) not depend on the mode.
#[logic(open, prophetic)]
pub fn modeless<A: Tuple, F: FnMut<A>>(_: F) -> bool {
    pearlite! { forall<f: F, args: A, f2: F, res: F::Output, mode: Mode>
        f.postcondition_mut(args, f2, res, mode) ==>
        f.postcondition_mut(args, f2, res, Mode::program_mode())
    }
}

/// Requirement for `Iterator::cloned`:
/// the postcondition of `clone` should (mostly) not depend on the mode.
#[logic(open, prophetic)]
pub fn modeless_clone<T: Clone>() -> bool {
    pearlite! {
        (forall<x, mode> T::clone.precondition((x,), mode))
        && (forall<x, y, mode>
            T::clone.postcondition((x,), y, mode) ==>
            T::clone.postcondition((x,), y, Mode::program_mode()))
    }
}

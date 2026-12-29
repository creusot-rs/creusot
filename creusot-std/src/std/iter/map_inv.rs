use crate::{invariant::Invariant, prelude::*, std::iter::ExactSizeIteratorSpec};
use core::iter::Iterator;

pub struct MapInv<I: Iterator, F> {
    pub iter: I,
    pub func: F,
    pub produced: Snapshot<Seq<I::Item>>,
}

/// The method [`map_inv`](MapInvExt::map_inv) of iterators.
pub trait MapInvExt: IteratorSpec {
    #[check(ghost)]
    #[requires(forall<e, i2> self.produces(Seq::singleton(e), i2) && inv(e) ==>
                    func.precondition((e, Snapshot::new(Seq::empty()))))]
    #[requires(MapInv::<Self, F>::reinitialize())]
    #[requires(MapInv::<Self, F>::preservation(self, func))]
    #[ensures(result == MapInv { iter: self, func, produced: Snapshot::new(Seq::empty())})]
    fn map_inv<B, F>(self, func: F) -> MapInv<Self, F>
    where
        Self: Sized,
        F: FnMut(Self::Item, Snapshot<Seq<Self::Item>>) -> B,
    {
        MapInv { iter: self, func, produced: snapshot! {Seq::empty()} }
    }
}

impl<I: IteratorSpec> MapInvExt for I {}

impl<I: IteratorSpec, B, F: FnMut(I::Item, Snapshot<Seq<I::Item>>) -> B> IteratorSpec
    for MapInv<I, F>
{
    #[logic(open, prophetic)]
    fn completed(&mut self) -> bool {
        pearlite! {
            (^self).produced.is_empty() &&
            self.iter.completed() && self.func == (^self).func
        }
    }

    #[logic(law)]
    fn produces_refl(self) {}

    #[logic(law)]
    fn produces_trans(a: Self, ab: Seq<Self::Item>, b: Self, bc: Seq<Self::Item>, c: Self) {
        proof_assert! {
            forall<i> 0 <= i && i <= b.produced.len() ==>
                c.produced.subsequence(0, i) == b.produced.subsequence(0, i)
        };
        proof_assert! {
            forall<fs1: Seq<&mut F>, s1: Seq<I::Item>, fs2: Seq<&mut F>, s2: Seq<I::Item>>
                #[trigger(fs1.len(), fs2.len(), a.iter.produces(s1, b.iter), b.iter.produces(s2, c.iter))]
                fs1.len() == ab.len() && a.produces_inner(ab, b, fs1, s1) &&
                fs2.len() == bc.len() && b.produces_inner(bc, c, fs2, s2) ==>
                a.produces_inner(ab.concat(bc), c, fs1.concat(fs2), s1.concat(s2))
        };
    }

    #[logic(open, prophetic, inline)]
    fn produces(self, visited: Seq<Self::Item>, succ: Self) -> bool {
        pearlite! {
            self.func.hist_inv(succ.func)
            && exists<fs: Seq<&mut F>> fs.len() == visited.len()
            && exists<s: Seq<I::Item>>
                #[trigger(self.iter.produces(s, succ.iter))]
                self.produces_inner(visited, succ, fs, s)
        }
    }
}

impl<I: IteratorSpec, B, F: FnMut(I::Item, Snapshot<Seq<I::Item>>) -> B> Invariant
    for MapInv<I, F>
{
    #[logic(open, prophetic)]
    fn invariant(self) -> bool {
        pearlite! {
            Self::reinitialize() &&
            Self::preservation_inv(self.iter, self.func, *self.produced) &&
            Self::next_precondition(self.iter, self.func, *self.produced)
        }
    }
}

impl<I: IteratorSpec, B, F: FnMut(I::Item, Snapshot<Seq<I::Item>>) -> B> Iterator for MapInv<I, F> {
    type Item = B;

    #[ensures(match result {
        None => self.completed(),
        Some(v) => (*self).produces_one(v, ^self)
    })]
    fn next(&mut self) -> Option<Self::Item> {
        let _old_self = snapshot! { *self };
        match self.iter.next() {
            Some(v) => {
                let _item = snapshot! { v };
                let func = &mut self.func;
                let _func = snapshot! { func };
                let r = func(v, self.produced);
                self.produced = snapshot! { self.produced.snoc(*_item) };
                snapshot! { _old_self.produces_one_invariant(*_item, r, *_func, self.iter) };
                let _ = self; // Make sure self is not resolve until here.
                Some(r)
            }
            None => {
                self.produced = snapshot! { Seq::empty() };
                None
            }
        }
    }

    #[ensures(I::size_hint.postcondition((&self.iter,), result))]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.iter.size_hint()
    }
}

impl<I: IteratorSpec, B, F: FnMut(I::Item, Snapshot<Seq<I::Item>>) -> B> MapInv<I, F> {
    /// The body of `produces`, for given witnesses.
    #[logic(open, prophetic, inline)]
    pub fn produces_inner(
        self,
        visited: Seq<B>,
        succ: Self,
        fs: Seq<&mut F>,
        s: Seq<I::Item>,
    ) -> bool {
        pearlite! {
            s.len() == visited.len() && self.iter.produces(s, succ.iter)
            && succ.produced.len() == self.produced.len() + s.len()
            && (forall<i> 0 <= i && i < self.produced.len() ==> succ.produced[i] == self.produced[i])
            && (forall<i> 0 <= i && i < s.len() ==> succ.produced[self.produced.len() + i] == s[i])
            && (forall<i> 1 <= i && i < fs.len() ==>  ^fs[i - 1] == * fs[i])
            && if visited.is_empty() { self.func == succ.func }
               else { *fs[0] == self.func &&  ^fs[visited.len() - 1] == succ.func }
            && forall<i> 0 <= i && i < visited.len() ==>
                 self.func.hist_inv(*fs[i])
                 && (*fs[i]).postcondition_mut((s[i], Snapshot::new(succ.produced.subsequence(0, self.produced.len() + i))), ^fs[i], visited[i])
        }
    }

    #[logic(open, prophetic, inline)]
    pub fn next_precondition(iter: I, func: F, produced: Seq<I::Item>) -> bool {
        pearlite! {
            forall<e: I::Item, i: I>
                inv(e) && iter.produces(Seq::singleton(e), i) ==>
                func.precondition((e, Snapshot::new(produced)))
        }
    }

    #[logic(prophetic)]
    #[ensures(produced.is_empty() ==> result == Self::preservation(iter, func))]
    pub fn preservation_inv(iter: I, func: F, produced: Seq<I::Item>) -> bool {
        let _ = Seq::<I::Item>::concat_empty;
        pearlite! {
            forall<s: Seq<I::Item>, e1: I::Item, e2: I::Item, f: &mut F, b: B, i: I>
                func.hist_inv(*f) ==>
                inv(s) && inv(e1) && inv(e2) && inv(f) ==>
                iter.produces(s.snoc(e1).snoc(e2), i) ==>
                (*f).postcondition_mut((e1, Snapshot::new(produced.concat(s))), ^f, b) ==>
                (^f).precondition((e2, Snapshot::new(produced.concat(s).snoc(e1))))
        }
    }

    #[logic(open, prophetic, inline)]
    pub fn preservation(iter: I, func: F) -> bool {
        pearlite! {
            forall<s: Seq<I::Item>, e1: I::Item, e2: I::Item, f: &mut F, b: B, i: I>
                func.hist_inv(*f) ==>
                inv(s) && inv(e1) && inv(e2) && inv(f) ==>
                iter.produces(s.snoc(e1).snoc(e2), i) ==>
                (*f).postcondition_mut((e1, Snapshot::new(s)), ^f, b) ==>
                (^f).precondition((e2, Snapshot::new(s.snoc(e1))))
        }
    }

    #[logic(open, prophetic, inline)]
    pub fn reinitialize() -> bool {
        pearlite! {
            forall<iter: &mut I, func: F>
                iter.completed() ==>
                Self::next_precondition(^iter, func, Seq::empty()) &&
                Self::preservation(^iter, func)
        }
    }

    #[logic]
    #[requires(inv(e) && inv(f))]
    #[requires(self.invariant())]
    #[requires(self.iter.produces(Seq::singleton(e), iter))]
    #[requires(*f == self.func)]
    #[requires((*f).postcondition_mut((e, self.produced), ^f, r) )]
    #[ensures(Self::preservation_inv(iter, ^f, self.produced.snoc(e)))]
    #[ensures(Self::next_precondition(iter, ^f, self.produced.snoc(e)))]
    #[ensures(forall<succ: Self>
        succ.iter == iter && succ.func == ^f && succ.produced.inner() == self.produced.snoc(e) ==>
        self.produces_one(r, succ))]
    fn produces_one_invariant(self, e: I::Item, r: B, f: &mut F, iter: I) {
        proof_assert! {
            forall<s: Seq<I::Item>> self.produced.snoc(e).concat(s) == self.produced.concat(s.cons(e))
        };
        proof_assert! {
            forall<s: Seq<I::Item>, e1: I::Item, e2: I::Item>
                Seq::singleton(e).concat(s.snoc(e1).snoc(e2)) == s.cons(e).snoc(e1).snoc(e2)
        };
        proof_assert! {
            forall<e2: I::Item> Seq::singleton(e).concat(Seq::singleton(e2)) == Seq::empty().snoc(e).snoc(e2)
        };
        let _ = Seq::<I::Item>::concat_empty;
    }

    #[logic(open, prophetic)]
    #[ensures(result == self.produces(Seq::singleton(visited), succ))]
    pub fn produces_one(self, visited: B, succ: Self) -> bool {
        proof_assert! {
            forall<e: I::Item> self.produced.snoc(e).subsequence(0, self.produced.len()) == self.produced.inner()
        };
        proof_assert! { forall<s: Seq<I::Item>> s.len() == 1 ==> s == Seq::singleton(s[0]) };
        pearlite! {
            exists<f: &mut F, e: I::Item>
                *f == self.func && ^f == succ.func
                && self.iter.produces(Seq::singleton(e), succ.iter)
                && succ.produced.inner() == self.produced.snoc(e)
                && (*f).postcondition_mut((e, self.produced), ^f, visited)
        }
    }
}

impl<I: ExactSizeIteratorSpec + IteratorSpec, B, F: FnMut(I::Item, Snapshot<Seq<I::Item>>) -> B>
    ExactSizeIterator for MapInv<I, F>
{
    fn len(&self) -> usize {
        self.iter.len()
    }
}

impl<I: ExactSizeIteratorSpec + IteratorSpec, B, F: FnMut(I::Item, Snapshot<Seq<I::Item>>) -> B>
    ExactSizeIteratorSpec for MapInv<I, F>
{
    #[logic(law)]
    fn size_hint_exact(&self, r: (usize, Option<usize>)) {
        self.iter.size_hint_exact(r)
    }
}

#[cfg(creusot)]
use crate::mode::Mode;
use crate::{invariant::Invariant, prelude::*, std::iter::ExactSizeIteratorSpec};
use core::iter::Iterator;

pub struct MapInv<I: Iterator, F> {
    pub iter: I,
    pub func: F,
    pub produced: Snapshot<Seq<I::Item>>,
}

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
    fn produces_trans(a: Self, ab: Seq<Self::Item>, b: Self, bc: Seq<Self::Item>, c: Self) {}

    #[logic(open, prophetic, inline)]
    fn produces(self, visited: Seq<Self::Item>, succ: Self) -> bool {
        pearlite! {
            self.func.hist_inv(succ.func)
            && exists<fs: Seq<&mut F>> fs.len() == visited.len()
            && exists<s: Seq<I::Item>> s.len() == visited.len() && self.iter.produces(s, succ.iter)
            && succ.produced.inner() == self.produced.concat(s)
<<<<<<< LEFT
            && (forall<i> 1 <= i && i < fs.len() ==>  ^fs[i - 1] == * fs[i])
            && if visited.is_empty() { self.func == succ.func }
               else { *fs[0] == self.func &&  ^fs[visited.len() - 1] == succ.func }
            && forall<i> 0 <= i && i < visited.len() ==>
                 self.func.hist_inv(*fs[i])
                 && (*fs[i]).postcondition_mut((s[i], Snapshot::new(self.produced.concat(s.subsequence(0, i)))), ^fs[i], visited[i])
||||||| BASE
            && (forall<i> 1 <= i && i < fs.len() ==>  ^fs[i - 1] == * fs[i])
            && if visited.len() == 0 { self.func == succ.func }
               else { *fs[0] == self.func &&  ^fs[visited.len() - 1] == succ.func }
            && forall<i> 0 <= i && i < visited.len() ==>
                 self.func.hist_inv(*fs[i])
                 && (*fs[i]).postcondition_mut((s[i], Snapshot::new(self.produced.concat(s.subsequence(0, i)))), ^fs[i], visited[i])
=======
            && (forall<i> 1 <= i && i < fs.len() ==> ^fs[i - 1] == * fs[i])
            && if visited.len() == 0 { self.func == succ.func }
               else { *fs[0] == self.func && ^fs[visited.len() - 1] == succ.func }
            && forall<i> 0 <= i && i < visited.len()
                ==> self.func.hist_inv(*fs[i])
                && (*fs[i]).postcondition_mut((s[i], Snapshot::new(self.produced.concat(s.subsequence(0, i)))), ^fs[i], visited[i], Mode::program_mode())
>>>>>>> RIGHT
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
            Self::next_precondition(self.iter, self.func, *self.produced) &&
            super::modeless(self.func)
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
        match self.iter.next() {
            Some(v) => {
                let produced = snapshot! { self.produced.snoc(v) };
                let r = (self.func)(v, self.produced);
                self.produced = produced;
                let _ = snapshot! { Self::produces_one_invariant };
                Some(r)
            }
            None => {
                self.produced = snapshot! { Seq::empty() };
                None
            }
        }
    }

    #[ensures(I::size_hint.postcondition((&self.iter,), result, mode!()))]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.iter.size_hint()
    }
}

impl<I: IteratorSpec, B, F: FnMut(I::Item, Snapshot<Seq<I::Item>>) -> B> MapInv<I, F> {
    #[logic(open, prophetic, inline)]
    pub fn next_precondition(iter: I, func: F, produced: Seq<I::Item>) -> bool {
        pearlite! {
            forall<e: I::Item, i: I>
                inv(e) && iter.produces(Seq::singleton(e), i)
                ==> forall<mode> func.precondition((e, Snapshot::new(produced)), mode)
        }
    }

    #[logic(prophetic)]
    #[ensures(produced.is_empty() ==> result == Self::preservation(iter, func))]
    pub fn preservation_inv(iter: I, func: F, produced: Seq<I::Item>) -> bool {
        pearlite! {
            forall<s: Seq<I::Item>, e1: I::Item, e2: I::Item, f: &mut F, b: B, i: I>
<<<<<<< LEFT
                func.hist_inv(*f) ==>
                inv(s) && inv(e1) && inv(e2) && inv(f) ==>
                iter.produces(s.snoc(e1).snoc(e2), i) ==>
                (*f).postcondition_mut((e1, Snapshot::new(produced.concat(s))), ^f, b) ==>
                (^f).precondition((e2, Snapshot::new(produced.concat(s).snoc(e1))))
||||||| BASE
                func.hist_inv(*f) ==>
                inv(s) && inv(e1) && inv(e2) && inv(f) ==>
                iter.produces(s.push_back(e1).push_back(e2), i) ==>
                (*f).postcondition_mut((e1, Snapshot::new(produced.concat(s))), ^f, b) ==>
                (^f).precondition((e2, Snapshot::new(produced.concat(s).push_back(e1))))
=======
                func.hist_inv(*f) && inv(s) && inv(e1) && inv(e2) && inv(f)
                && iter.produces(s.push_back(e1).push_back(e2), i)
                && (*f).postcondition_mut((e1, Snapshot::new(produced.concat(s))), ^f, b, Mode::program_mode())
                ==> forall<mode> (^f).precondition((e2, Snapshot::new(produced.concat(s).push_back(e1))), mode)
>>>>>>> RIGHT
        }
    }

    #[logic(open, prophetic, inline)]
    pub fn preservation(iter: I, func: F) -> bool {
        pearlite! {
            forall<s: Seq<I::Item>, e1: I::Item, e2: I::Item, f: &mut F, b: B, i: I>
<<<<<<< LEFT
                func.hist_inv(*f) ==>
                inv(s) && inv(e1) && inv(e2) && inv(f) ==>
                iter.produces(s.snoc(e1).snoc(e2), i) ==>
                (*f).postcondition_mut((e1, Snapshot::new(s)), ^f, b) ==>
                (^f).precondition((e2, Snapshot::new(s.snoc(e1))))
||||||| BASE
                func.hist_inv(*f) ==>
                inv(s) && inv(e1) && inv(e2) && inv(f) ==>
                iter.produces(s.push_back(e1).push_back(e2), i) ==>
                (*f).postcondition_mut((e1, Snapshot::new(s)), ^f, b) ==>
                (^f).precondition((e2, Snapshot::new(s.push_back(e1))))
=======
                func.hist_inv(*f) && inv(s) && inv(e1) && inv(e2) && inv(f)
                && iter.produces(s.push_back(e1).push_back(e2), i)
                && (*f).postcondition_mut((e1, Snapshot::new(s)), ^f, b, Mode::program_mode())
                ==> forall<mode> (^f).precondition((e2, Snapshot::new(s.push_back(e1))), mode)
>>>>>>> RIGHT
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
    #[requires((*f).postcondition_mut((e, self.produced), ^f, r, Mode::program_mode()))]
    #[ensures(Self::preservation_inv(iter, ^f, self.produced.snoc(e)))]
    #[ensures(Self::next_precondition(iter, ^f, self.produced.snoc(e)))]
    fn produces_one_invariant(self, e: I::Item, r: B, f: &mut F, iter: I) {
        proof_assert! {
            forall<s: Seq<I::Item>, e1: I::Item, e2: I::Item, i: I>
<<<<<<< LEFT
                iter.produces(s.snoc(e1).snoc(e2), i) ==>
                self.iter.produces(s.cons(e).snoc(e1).snoc(e2), i)
||||||| BASE
                iter.produces(s.push_back(e1).push_back(e2), i) ==>
                self.iter.produces(s.push_front(e).push_back(e1).push_back(e2), i)
=======
                iter.produces(s.push_back(e1).push_back(e2), i)
                ==> self.iter.produces(s.push_front(e).push_back(e1).push_back(e2), i)
>>>>>>> RIGHT
        }
    }

    #[logic(open, prophetic)]
    #[ensures(result == self.produces(Seq::singleton(visited), succ))]
    pub fn produces_one(self, visited: B, succ: Self) -> bool {
        pearlite! {
            exists<f: &mut F, e: I::Item>
                *f == self.func && ^f == succ.func
                && self.iter.produces(Seq::singleton(e), succ.iter)
<<<<<<< LEFT
                && succ.produced.inner() == self.produced.snoc(e)
                && (*f).postcondition_mut((e, self.produced), ^f, visited)
||||||| BASE
                && succ.produced.inner() == self.produced.push_back(e)
                && (*f).postcondition_mut((e, self.produced), ^f, visited)
=======
                && succ.produced.inner() == self.produced.push_back(e)
                && (*f).postcondition_mut((e, self.produced), ^f, visited, Mode::program_mode())
>>>>>>> RIGHT
        }
    }
}

impl<I: ExactSizeIteratorSpec + IteratorSpec, B, F: FnMut(I::Item, Snapshot<Seq<I::Item>>) -> B>
    ExactSizeIterator for MapInv<I, F>
{
<<<<<<< LEFT
||||||| BASE
    #[ensures(Self::size_hint.postcondition((self,), (result, Some(result))))]
=======
    #[ensures(Self::size_hint.postcondition((self,), (result, Some(result)), mode!()))]
>>>>>>> RIGHT
    fn len(&self) -> usize {
        self.iter.len()
    }
}

impl<I: ExactSizeIteratorSpec + IteratorSpec, B, F: FnMut(I::Item, Snapshot<Seq<I::Item>>) -> B>
    ExactSizeIteratorSpec for MapInv<I, F>
{
    #[logic(law)]
<<<<<<< LEFT
||||||| BASE
    #[requires(Self::size_hint.postcondition((self,), r))]
    #[ensures(r.1 == Some(r.0))]
=======
    #[requires(exists<mode> Self::size_hint.postcondition((self,), r, mode))]
    #[ensures(r.1 == Some(r.0))]
>>>>>>> RIGHT
    fn size_hint_exact(&self, r: (usize, Option<usize>)) {
        self.iter.size_hint_exact(r)
    }
}

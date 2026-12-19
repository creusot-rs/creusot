extern crate creusot_std;
use creusot_std::{invariant::Invariant, logic::Seq, prelude::*};

pub mod common;
use common::{DoubleEndedIterator, ExactSizeIterator, Iterator};

struct IterMut<'a, T> {
    pub inner: &'a mut [T],
}

impl<'a, T> Invariant for IterMut<'a, T> {
    #[logic(open, prophetic)]
    fn invariant(self) -> bool {
        // Property that is always true but we must carry around..
        pearlite! { (^self.inner)@.len() == (*self.inner)@.len() }
    }
}

impl<'a, T> Iterator for IterMut<'a, T> {
    type Item = &'a mut T;

    #[logic(open, prophetic)]
    fn completed(&mut self) -> bool {
        pearlite! { resolve(self.inner) && self.inner@.is_empty() }
    }

    #[logic(open, inline)]
    fn produces(self, visited: Seq<Self::Item>, tl: Self) -> bool {
        pearlite! {
            self.inner@.len() == visited.len() + tl.inner@.len()
            && (forall<i> 0 <= i && i < visited.len() ==> visited[i] == &mut self.inner[i])
            && (forall<i> 0 <= i && i < tl.inner@.len() ==> &mut tl.inner[i] == &mut self.inner[visited.len() + i])
        }
    }

    #[logic(open, law)]
    fn produces_refl(self) {}

    #[logic(open, law)]
    fn produces_trans(a: Self, ab: Seq<Self::Item>, b: Self, bc: Seq<Self::Item>, c: Self) {}

    fn next(&mut self) -> Option<Self::Item> {
        self.inner.split_off_first_mut()
    }

    #[ensures(result.0@ == self.inner@.len())]
    #[ensures(result.1 == Some(result.0))]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let l = self.inner.len();
        (l, Some(l))
    }
}

impl<'a, T> IterMut<'a, T> {
    #[ensures(result == self)]
    fn into_iter(self) -> Self {
        self
    }
}

impl<'a, T> ExactSizeIterator for IterMut<'a, T> {
    #[ensures(result@ == self.inner@.len())]
    fn len(&self) -> usize {
        self.inner.len()
    }

    #[logic(law)]
    fn size_hint_exact(&self, r: (usize, Option<usize>)) {}
}

impl<'a, T> DoubleEndedIterator for IterMut<'a, T> {
    #[logic(open, inline)]
    fn produces_back(self, visited: Seq<Self::Item>, o: Self) -> bool {
        pearlite! {
            self.inner@.len() == visited.len() + o.inner@.len()
            && (forall<i> 0 <= i && i < visited.len() ==> visited[i] == &mut self.inner[self.inner@.len() - 1 - i])
            && (forall<i> 0 <= i && i < o.inner@.len() ==> &mut o.inner[i] == &mut self.inner[i])
        }
    }

    #[logic(open, prophetic)]
    fn completed_back(&mut self) -> bool {
        self.completed()
    }

    #[logic(law)]
    fn produces_back_refl(self) {}

    #[logic(law)]
    fn produces_back_trans(a: Self, ab: Seq<Self::Item>, b: Self, bc: Seq<Self::Item>, c: Self) {}

    #[logic(law)]
    fn size_hint_back_spec(&self, r: (usize, Option<usize>)) {}

    fn next_back(&mut self) -> Option<Self::Item> {
        self.inner.split_off_last_mut()
    }
}

#[ensures(result.inner@ == v@)]
#[ensures((^result.inner)@ == (^v)@)]
#[ensures((^v)@.len() == v@.len())]
fn iter_mut<'a, T>(v: &'a mut Vec<T>) -> IterMut<'a, T> {
    IterMut { inner: &mut v[..] }
}

#[ensures((^v)@.len() == v@.len())]
#[ensures(forall<i> 0 <= i && i < v@.len() ==> (^v)[i]@ == 0)]
pub fn all_zero(v: &mut Vec<usize>) {
    let mut it = iter_mut(v).into_iter();
    let iter_old = snapshot! { it };
    let mut produced = snapshot! { Seq::empty() };
    #[invariant(iter_old.produces(produced.inner(), it))]
    #[invariant(forall<i> 0 <= i && i < produced.len() ==> (^produced[i])@ == 0)]
    loop {
        match it.next() {
            Some(x) => {
                produced = snapshot! { produced.concat(Seq::singleton(x)) };
                *x = 0;
            }
            None => break,
        }
    }
}

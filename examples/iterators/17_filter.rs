#![feature(unboxed_closures)]
extern crate creusot_std;

use creusot_std::{
    invariant::Invariant,
    logic::{Mapping, such_that},
    prelude::*,
};

pub mod common;
use common::Iterator;

pub struct Filter<I: Iterator, F: FnMut(&I::Item) -> bool> {
    pub iter: I,
    pub func: F,
}

impl<I: Iterator, F: FnMut(&I::Item) -> bool> Invariant for Filter<I, F> {
    #[logic(prophetic)]
    fn invariant(self) -> bool {
        no_precondition(self.func) && immutable(self.func) && precise(self.func)
    }
}

/// trivial precondition: simplification for sake of proof complexity
#[logic(open, prophetic)]
pub fn no_precondition<A, F: FnMut(A) -> bool>(_: F) -> bool {
    pearlite! { forall<f: F, i: A> inv(f) && inv(i) ==> f.precondition((i,)) }
}

/// immutable state: simplification for sake of proof complexity
#[logic(open, prophetic)]
pub fn immutable<A, F: FnMut(A) -> bool>(_: F) -> bool {
    pearlite! { forall<f: F, g: F> f.hist_inv(g) ==> f == g }
}

// precision of postcondition. In some sense this is not *necessary*, but without this we cannot
// prove that we return *all* elements for all elements where the predicate evaluated to true, since
// we don't actually have access to the closure's return value directly, only what the postcondition
// says about it.
#[logic(open, prophetic)]
pub fn precise<A, F: FnMut(A) -> bool>(_: F) -> bool {
    pearlite! { forall<f1: F, f2: F, i> !(f1.postcondition_mut((i,), f2, true) && f1.postcondition_mut((i,), f2, false)) }
}

#[logic]
#[variant(n)]
#[requires(0 < n)]
#[requires(forall<i> 0 <= i && i < n ==> 0 <= f[i])]
#[requires(forall<i, j> 0 <= i && i < j && j < n ==> f[i] < f[j])]
#[ensures(n - 1 <= f[n - 1])]
fn monotone_mapping_le(f: Mapping<Int, Int>, n: Int) {
    if n > 1 {
        monotone_mapping_le(f, n - 1)
    }
}

impl<I: Iterator, F: FnMut(&I::Item) -> bool> Iterator for Filter<I, F> {
    type Item = I::Item;

    #[logic(open, prophetic)]
    fn completed(&mut self) -> bool {
        pearlite! {
            (exists<s: Seq<_>, e: &mut I > self.iter.produces(s, *e) && e.completed() &&
                forall<i> 0 <= i && i < s.len() ==> (*self).func.postcondition_mut((&s[i],), (^self).func, false))
            && (*self).func == (^self).func
        }
    }

    #[logic(open, law)]
    fn produces_refl(self) {}

    #[logic(law)]
    fn produces_trans(a: Self, ab: Seq<Self::Item>, b: Self, bc: Seq<Self::Item>, c: Self) {
        proof_assert! {
            a.invariant() ==> {
                let s1 = produces_elim_seq(a, ab, b);
                let f1 = produces_elim_mapping(a, ab, b, s1);
                let s2 = produces_elim_seq(b, bc, c);
                let f2 = produces_elim_mapping(b, bc, c, s2);
                let _ = produces_intro(a, ab.concat(bc), c, s1.concat(s2),
                    |i| if i < ab.len() { f1[i] } else { s1.len() + f2[i - ab.len()] });
                a.produces(ab.concat(bc), c)
            }
        }
    }

    #[logic(open, prophetic)]
    fn produces(self, visited: Seq<Self::Item>, succ: Self) -> bool {
        pearlite! {
            self.invariant() ==>
            self.func.hist_inv(succ.func) &&
            // f here is a mapping from indices of `visited` to those of `s`, where `s` is the whole sequence produced by the underlying iterator
            // Interestingly, Z3 guesses `f` quite readily but gives up *totally* on `s`. However, the addition of the final assertions on the correctness of the values
            // blocks z3's guess for `f`.
            exists<s: Seq<Self::Item>, f: Mapping<Int, Int>> produces_inner(self, visited, succ, s, f)
        }
    }

    fn next(&mut self) -> Option<I::Item> {
        let old_self = snapshot! { self };
        let mut produced = snapshot! { Seq::empty() };

        #[invariant(self.func == old_self.func)]
        #[invariant(forall<i> 0 <= i && i < produced.len() ==> self.func.postcondition_mut((&produced[i],), self.func, false))]
        #[invariant(old_self.iter.produces(*produced, self.iter))]
        while let Some(n) = self.iter.next() {
            produced = snapshot! { produced.concat(Seq::singleton(n)) };
            if (self.func)(&n) {
                snapshot! { produces_intro(**old_self, Seq::singleton(n), *self, *produced, |_| produced.len() - 1) };
                return Some(n);
            }
        }

        None
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let (_, upper) = self.iter.size_hint();
        let _ = snapshot! { monotone_mapping_le };
        (0, upper) // can't know a lower bound, due to the predicate
    }
}

#[check(ghost)]
#[requires(immutable(f))]
#[requires(no_precondition(f))]
#[requires(precise(f))]
#[ensures(result.iter == iter && result.func == f)]
pub fn filter<I: Iterator, P>(iter: I, f: P) -> Filter<I, P>
where
    P: for<'a> FnMut(&I::Item) -> bool,
{
    Filter { iter, func: f }
}

#[ensures(forall< i> 0 <= i && i < result@.len() ==> result[i] < n)]
#[ensures(forall< i> 0 <= i && i < result@.len() ==> v@.contains(result[i]))]
pub fn less_than(v: Vec<u32>, n: u32) -> Vec<u32> {
    v.into_iter()
        .filter(
            #[ensures(result == (*i < n))]
            |i| *i < n,
        )
        .collect()
}

/// The body of `produces`, for given witnesses.
#[logic(open, prophetic, inline)]
pub fn produces_inner<I: Iterator, F: FnMut(&I::Item) -> bool>(
    this: Filter<I, F>,
    visited: Seq<I::Item>,
    succ: Filter<I, F>,
    s: Seq<I::Item>,
    f: Mapping<Int, Int>,
) -> bool {
    pearlite! {
        this.iter.produces(s, succ.iter) &&
                (forall<i> 0 <= i && i < visited.len() ==> 0 <= f[i] && f[i] < s.len()) &&
                // f is a monotone mapping
                (forall<i, j> 0 <= i && i < j && j < visited.len() ==> f[i] < f[j]) &&
                (forall<i> 0 <= i && i < visited.len() ==> visited[i] == s[f[i]]) &&
                (forall<i> 0 <= i &&  i < s.len() ==>
                    (exists<j> 0 <= j && j < visited.len() && f[j] == i) == this.func.postcondition_mut((&s[i],), this.func, true))
    }
}

/// First witness of the existential quantifiers of `produces`.
#[logic(prophetic)]
#[requires(exists<s: Seq<I::Item>, f: Mapping<Int, Int>> produces_inner(this, visited, succ, s, f))]
#[ensures(exists<f: Mapping<Int, Int>> produces_inner(this, visited, succ, result, f))]
fn produces_elim_seq<I: Iterator, F: FnMut(&I::Item) -> bool>(
    this: Filter<I, F>,
    visited: Seq<I::Item>,
    succ: Filter<I, F>,
) -> Seq<I::Item> {
    such_that(
        |s| pearlite! { exists<f: Mapping<Int, Int>> produces_inner(this, visited, succ, s, f) },
    )
}

/// Second witness of the existential quantifiers of `produces`.
#[logic(prophetic)]
#[requires(exists<f: Mapping<Int, Int>> produces_inner(this, visited, succ, s, f))]
#[ensures(produces_inner(this, visited, succ, s, result))]
fn produces_elim_mapping<I: Iterator, F: FnMut(&I::Item) -> bool>(
    this: Filter<I, F>,
    visited: Seq<I::Item>,
    succ: Filter<I, F>,
    s: Seq<I::Item>,
) -> Mapping<Int, Int> {
    such_that(|f| produces_inner(this, visited, succ, s, f))
}

/// Proves `produces` from explicit witnesses.
#[logic(prophetic)]
#[requires(this.invariant() ==> this.func.hist_inv(succ.func) && produces_inner(this, visited, succ, s, f))]
#[ensures(this.invariant() ==> this.func.hist_inv(succ.func) &&
    exists<s: Seq<I::Item>, f: Mapping<Int, Int>> produces_inner(this, visited, succ, s, f))]
fn produces_intro<I: Iterator, F: FnMut(&I::Item) -> bool>(
    this: Filter<I, F>,
    visited: Seq<I::Item>,
    succ: Filter<I, F>,
    s: Seq<I::Item>,
    f: Mapping<Int, Int>,
) {
}

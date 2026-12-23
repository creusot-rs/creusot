#[cfg(creusot)]
use crate::logic::{Mapping, such_that};
use crate::prelude::*;
use core::iter::Filter;

pub trait FilterExt<I, F> {
    #[logic]
    fn iter(self) -> I;

    #[logic]
    fn func(self) -> F;
}

impl<I, F> FilterExt<I, F> for Filter<I, F> {
    #[logic(opaque)]
    fn iter(self) -> I {
        dead
    }

    #[logic(opaque)]
    fn func(self) -> F {
        dead
    }
}

impl<I: Iterator, F: FnMut(&I::Item) -> bool> Invariant for Filter<I, F> {
    #[logic(prophetic, open, inline)]
    #[ensures(result ==> inv(self.iter()) && inv(self.func()))]
    fn invariant(self) -> bool {
        inv(self.iter()) && inv(self.func()) && private_invariant(self)
    }
}

#[logic(prophetic)]
pub fn private_invariant<I: Iterator, F: FnMut(&I::Item) -> bool>(f: Filter<I, F>) -> bool {
    no_precondition(f.func()) && immutable(f.func()) && precise(f.func())
}

/// Asserts that `f` has no precondition: any closure state can be called with any input value
/// In a future release this restriction may be lifted or weakened
#[logic(open, prophetic)]
pub fn no_precondition<A, F: FnMut(A) -> bool>(_: F) -> bool {
    pearlite! { forall<f: F, i: A> inv(f) && inv(i) ==> f.precondition((i,)) }
}

/// Asserts that the captures of `f` are used immutably
/// In a future release this restriction may be lifted or weakened
#[logic(open, prophetic)]
pub fn immutable<A, F: FnMut(A) -> bool>(_: F) -> bool {
    pearlite! { forall<f: F, g: F> f.hist_inv(g) ==> f == g }
}

/// Asserts that the postcondition of `f` is *precise*: that there are never two possible values
/// matching the postcondition
// precision of postcondition. This is not *necessary*, but simplifies the proof that we have
// returned *all* elements which evaluate to true. If we remove this we could prove an alternate
// statement of produces that says we returned `true` for elements in `visited`, and `false` for
// ones which we didn't remove. *if* the postcondition happened to be precise, these two statements
// would be equivalent .
#[logic(open, prophetic)]
pub fn precise<A, F: FnMut(A) -> bool>(_: F) -> bool {
    pearlite! { forall<f1: F, f2: F, i> !(f1.postcondition_mut((i,), f2, true) && f1.postcondition_mut((i,), f2, false)) }
}

impl<I: IteratorSpec, F: FnMut(&I::Item) -> bool> IteratorSpec for Filter<I, F> {
    #[logic(open, prophetic)]
    fn completed(&mut self) -> bool {
        pearlite! {
            (exists<s: Seq<_>, e: &mut I > self.iter().produces(s, *e) && e.completed() &&
                forall<i> 0 <= i && i < s.len() ==> (*self).func().postcondition_mut((&s[i],), (^self).func(), false))
            && (*self).func() == (^self).func()
        }
    }

    #[logic(open, prophetic)]
    fn produces(self, visited: Seq<Self::Item>, succ: Self) -> bool {
        pearlite! {
            private_invariant(self) ==>
            self.func().hist_inv(succ.func()) &&
            // f here is a mapping from indices of `visited` to those of `s`, where `s` is the whole sequence produced by the underlying iterator
            // Interestingly, Z3 guesses `f` quite readily but gives up *totally* on `s`. However, the addition of the final assertions on the correctness of the values
            // blocks z3's guess for `f`.
            exists<s: Seq<Self::Item>, f: Mapping<Int, Int>> produces_inner(self, visited, succ, s, f)
        }
    }

    #[logic(law)]
    fn produces_refl(self) {}

    #[logic(law)]
    fn produces_trans(a: Self, ab: Seq<Self::Item>, b: Self, bc: Seq<Self::Item>, c: Self) {
        proof_assert! {
            private_invariant(a) ==> {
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
}

/// The body of `produces`, for given witnesses.
#[logic(open, prophetic, inline)]
pub fn produces_inner<I: IteratorSpec, F: FnMut(&I::Item) -> bool>(
    this: Filter<I, F>,
    visited: Seq<I::Item>,
    succ: Filter<I, F>,
    s: Seq<I::Item>,
    f: Mapping<Int, Int>,
) -> bool {
    pearlite! {
        this.iter().produces(s, succ.iter()) &&
                (forall<i> 0 <= i && i < visited.len() ==> 0 <= f[i] && f[i] < s.len()) &&
                // `f` is a monotone mapping
                (forall<i, j> 0 <= i && i < j && j < visited.len() ==> f[i] < f[j]) &&
                (forall<i> 0 <= i && i < visited.len() ==> visited[i] == s[f[i]]) &&
                (forall<i> 0 <= i &&  i < s.len() ==>
                    (exists<j> 0 <= j && j < visited.len() && f[j] == i) == this.func().postcondition_mut((&s[i],), this.func(), true))
    }
}

/// First witness of the existential quantifiers of `produces`.
#[logic(prophetic)]
#[requires(exists<s: Seq<I::Item>, f: Mapping<Int, Int>> produces_inner(this, visited, succ, s, f))]
#[ensures(exists<f: Mapping<Int, Int>> produces_inner(this, visited, succ, result, f))]
fn produces_elim_seq<I: IteratorSpec, F: FnMut(&I::Item) -> bool>(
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
fn produces_elim_mapping<I: IteratorSpec, F: FnMut(&I::Item) -> bool>(
    this: Filter<I, F>,
    visited: Seq<I::Item>,
    succ: Filter<I, F>,
    s: Seq<I::Item>,
) -> Mapping<Int, Int> {
    such_that(|f| produces_inner(this, visited, succ, s, f))
}

/// Proves `produces` from explicit witnesses.
#[logic(prophetic)]
#[requires(private_invariant(this) ==> this.func().hist_inv(succ.func()) && produces_inner(this, visited, succ, s, f))]
// Stated with `produces_inner` rather than `this.produces(visited, succ)` to avoid a dependency loop.
#[ensures(private_invariant(this) ==> this.func().hist_inv(succ.func()) &&
    exists<s: Seq<I::Item>, f: Mapping<Int, Int>> produces_inner(this, visited, succ, s, f))]
fn produces_intro<I: IteratorSpec, F: FnMut(&I::Item) -> bool>(
    this: Filter<I, F>,
    visited: Seq<I::Item>,
    succ: Filter<I, F>,
    s: Seq<I::Item>,
    f: Mapping<Int, Int>,
) {
}

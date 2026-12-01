use crate::prelude::*;
#[cfg(creusot)]
use crate::resolve::structural_resolve;

/// Iterator for sequences.
///
/// This provides all three variants of `IntoIter` for `Seq`:
/// `Iter<T>`, `Iter<&T>`, `Iter<&mut T>`.
///
/// This is a different type from `Seq` to enable `IntoIterator for &mut Seq<T>`
/// (if `Seq` were an iterator, that would conflict with `IntoIterator for I where I: Iterator`).
///
/// # Ghost code and variants
///
/// This iterator is only obtainable in ghost code.
///
/// To use it in a `for` loop, a variant must be declared:
/// ```rust,creusot
/// # use creusot_std::prelude::*;
/// # #[requires(true)]
/// fn iter_on_seq<T>(s: Seq<T>) {
///     let len = snapshot!(s.len());
///     #[variant(len - produced.len())]
///     for i in s {
///         // ...
///     }
/// }
/// ```
pub struct Iter<T>(Seq<T>);

impl<T> View for Iter<T> {
    type ViewTy = Seq<T>;
    #[logic]
    fn view(self) -> Self::ViewTy {
        self.0
    }
}

impl<T> Iterator for Iter<T> {
    type Item = T;

    #[check(ghost)]
    #[ensures(match result {
        None => self.completed(),
        Some(v) => (*self).produces(Seq::singleton(v), ^self)
    })]
    fn next(&mut self) -> Option<T> {
        self.0.pop_front()
    }
}

impl<T> IteratorSpec for Iter<T> {
    #[logic(prophetic, inline, open)]
    fn produces(self, visited: Seq<T>, o: Self) -> bool {
        pearlite! { self@ == visited.concat(o@) }
    }

    #[logic(prophetic, inline, open)]
    fn completed(&mut self) -> bool {
        pearlite! { self@ == Seq::empty() }
    }

    #[logic(law)]
    #[ensures(self.produces(Seq::empty(), self))]
    fn produces_refl(self) {}

    #[logic(law)]
    #[requires(a.produces(ab, b))]
    #[requires(b.produces(bc, c))]
    #[ensures(a.produces(ab.concat(bc), c))]
    fn produces_trans(a: Self, ab: Seq<Self::Item>, b: Self, bc: Seq<Self::Item>, c: Self) {}
}

impl<T> IntoIterator for Seq<T> {
    type Item = T;
    type IntoIter = Iter<T>;

    #[check(ghost)]
    #[ensures(self == result@)]
    fn into_iter(self) -> Self::IntoIter {
        Iter(self)
    }
}

impl<'a, T> IntoIterator for &'a Seq<T> {
    type Item = &'a T;
    type IntoIter = Iter<&'a T>;

    #[check(ghost)]
    #[ensures(*self == result@.to_owned_seq())]
    fn into_iter(self) -> Self::IntoIter {
        Iter(self.as_refs())
    }
}

impl<'a, T> IntoIterator for &'a mut Seq<T> {
    type Item = &'a mut T;
    type IntoIter = Iter<&'a mut T>;

    #[check(ghost)]
    #[ensures(result@.len() == self.len())]
    #[ensures((^self).len() == self.len())]
    #[ensures(forall<i> 0 <= i && i < self.len() ==> *result@[i] == (*self)[i])]
    #[ensures(forall<i> 0 <= i && i < self.len() ==> ^result@[i] == (^self)[i])]
    fn into_iter(self) -> Self::IntoIter {
        Iter(self.as_muts())
    }
}

impl<T> Resolve for Iter<T> {
    #[logic(open, prophetic, inline)]
    #[creusot::trusted_trivial_if_param_trivial]
    fn resolve(self) -> bool {
        pearlite! { resolve(self@) }
    }

    #[logic(prophetic)]
    #[requires(structural_resolve(self))]
    #[ensures(self.resolve())]
    fn resolve_coherence(self) {}
}

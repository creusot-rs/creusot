extern crate creusot_std;
use creusot_std::{logic::Seq, prelude::*};

// Modeling `extend`.
//
// pub trait Extend<A> {
//     fn extend<T>(&mut self, iter: T)
//     where
//         T: IntoIterator<Item = A>;

//     fn extend_one(&mut self, item: A) { ... }
//     fn extend_reserve(&mut self, additional: usize) { ... }
// }
//
// Here we prove the specific instance of `extend` for `Vec<T>`.
#[ensures(
  exists<done: &mut I, prod: Seq<_>>
    done.completed() && iter.produces(prod, *done) &&
    (^vec)@.len() == vec@.len() + prod.len() &&
    (forall<i> 0 <= i && i < vec@.len() ==> (^vec)[i] == vec[i]) &&
    (forall<i> 0 <= i && i < prod.len() ==> (^vec)[vec@.len() + i] == prod[i])
)]
pub fn extend<T, I: IteratorSpec<Item = T>>(vec: &mut Vec<T>, iter: I) {
    let old_vec = snapshot! { vec };

    #[invariant(vec@.len() == old_vec@.len() + produced.len())]
    #[invariant(forall<i> 0 <= i && i < old_vec@.len() ==> vec[i] == old_vec[i])]
    #[invariant(forall<i> 0 <= i && i < produced.len() ==> vec[old_vec@.len() + i] == produced[i])]
    for x in iter {
        vec.push(x);
    }
}

// fn collect<B>(self) -> B where
//     B: FromIteratorSpec<Self::Item>,
//
//  We prove the specific instance for vector
#[ensures(
  exists<done: &mut I, prod: Seq<_>>
    resolve(^done) && done.completed() && iter.produces(prod, *done) && result@ == prod
)]
pub fn collect<I: IteratorSpec>(iter: I) -> Vec<I::Item> {
    let mut res = Vec::new();

    #[invariant(res@.ext_eq(*produced))]
    for x in iter {
        res.push(x);
    }
    res
}

pub fn extend_index(mut v1: Vec<u32>, v2: Vec<u32>) {
    let oldv1 = snapshot! { v1 };
    let oldv2 = snapshot! { v2 };
    extend(&mut v1, v2.into_iter());

    proof_assert! { v1@.ext_eq(oldv1@.concat(oldv2@)) };
}

#[requires(forall<prod: Seq<u32>, fin: I> iter.produces(prod, fin) ==>
            forall<i> 0 <= i && i < prod.len() ==> prod[i]@ == i)]
pub fn collect_example<I: IteratorSpec<Item = u32>>(iter: I) {
    let v: Vec<u32> = collect(iter);

    proof_assert! { forall<i> 0 <= i && i < v@.len() ==> v[i]@ == i };
}

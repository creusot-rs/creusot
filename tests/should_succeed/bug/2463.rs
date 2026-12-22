#![feature(step_trait, range_bounds_is_empty)]
extern crate creusot_std;
use core::{
    iter::Step,
    ops::{Bound, RangeBounds},
    sync::atomic::Ordering,
};
use creusot_std::{
    prelude::*,
    std::sync::{
        atomic_sc::{AtomicI32, ordering::SeqCst},
        committer::Committer,
    },
};

#[ensures(result == 7i32)]
pub fn fetch_sub() -> i32 {
    let (a, mut perm) = AtomicI32::new(10);
    a.fetch_sub(
        3,
        Ordering::SeqCst,
        ghost! { |c: &mut Committer<AtomicI32, i32, SeqCst, SeqCst>| {
            c.shoot_load(&perm);
            c.shoot_store(&mut perm);
        }},
    );
    a.into_inner(perm)
}

#[ensures(result.1)]
pub fn forward_overflowing() -> (u8, bool) {
    Step::forward_overflowing(250u8, 10)
}

#[ensures(result == (13u8, false))]
pub fn forward_no_overflow() -> (u8, bool) {
    Step::forward_overflowing(3u8, 10)
}

#[ensures(result.1)]
pub fn backward_overflowing() -> (u8, bool) {
    Step::backward_overflowing(1u8, 5)
}

#[ensures(result == (2u8, false))]
pub fn backward_no_overflow() -> (u8, bool) {
    Step::backward_overflowing(7u8, 5)
}

pub fn is_empty() {
    let r: (Bound<u32>, Bound<u32>) = (Bound::Excluded(0), Bound::Excluded(1));
    assert!(!r.is_empty());
    let r: (Bound<u32>, Bound<u32>) = (Bound::Excluded(1), Bound::Excluded(1));
    assert!(r.is_empty());
    let r: (Bound<u32>, Bound<u32>) = (Bound::Included(1), Bound::Included(1));
    assert!(!r.is_empty());
}

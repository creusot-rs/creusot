#![allow(ambiguous_wide_pointer_comparisons)]
#![feature(ptr_metadata)]
extern crate creusot_std;
use creusot_std::prelude::*;
#[cfg(creusot)]
use std::ptr::metadata;

// Primitive comparisons of raw pointers are those of their deep models.

#[ensures(result == (p.deep_model() == q.deep_model()))]
pub fn eq<T: ?Sized>(p: *const T, q: *const T) -> bool {
    p == q
}

#[ensures(result == (p.deep_model() != q.deep_model()))]
pub fn ne<T: ?Sized>(p: *mut T, q: *mut T) -> bool {
    p != q
}

#[ensures(result == (p.deep_model() == q.deep_model()))]
pub fn ref_eq<T: ?Sized>(p: *const T, q: *const T) -> bool {
    &p == &q
}

#[ensures(result == (p.deep_model() < q.deep_model()))]
pub fn lt<T>(p: *const T, q: *const T) -> bool {
    p < q
}

#[ensures(result == (p.deep_model() <= q.deep_model()))]
pub fn le<T>(p: *const T, q: *const T) -> bool {
    p <= q
}

#[ensures(result == (p.deep_model() > q.deep_model()))]
pub fn gt<T>(p: *mut T, q: *mut T) -> bool {
    p > q
}

#[ensures(result == (p.deep_model() >= q.deep_model()))]
pub fn ge<T>(p: *mut T, q: *mut T) -> bool {
    p >= q
}

// Thin pointers are compared by address.
#[ensures(result.0 == (p.addr_logic() == q.addr_logic()))]
#[ensures(result.1 == (p.addr_logic() < q.addr_logic()))]
#[ensures(result.2 == (p.addr_logic() >= q.addr_logic()))]
pub fn thin<T>(p: *const T, q: *const T) -> (bool, bool, bool) {
    (p == q, p < q, p >= q)
}

#[ensures(result == (p.deep_model() < q.deep_model()))]
pub fn slice_lt<T>(p: *const [T], q: *const [T]) -> bool {
    p < q
}

// Slice pointers are compared by address, then by length.
#[ensures(result.0 == (p.addr_logic() == q.addr_logic() && p.len() == q.len()))]
#[ensures(result.1 == (p.addr_logic() < q.addr_logic()
    || p.addr_logic() == q.addr_logic() && p.len() < q.len()))]
#[ensures(result.2 == (p.addr_logic() > q.addr_logic()
    || p.addr_logic() == q.addr_logic() && p.len() >= q.len()))]
pub fn slice<T>(p: *const [T], q: *const [T]) -> (bool, bool, bool) {
    (p == q, p < q, p >= q)
}

pub fn total<T>(p: *const T, q: *const T) {
    assert!(p < q || p == q || p > q);
}

// Unsizing adds the length to the pointer.
pub fn unsize(p: *const [u8; 4]) {
    let q: *const [u8] = p;
    let r: *const [u8] = p as *const [u8; 2];
    proof_assert!(q.len() == 4usize && r.len() == 2usize);
    proof_assert!(q.thin() == p as *const u8);
    assert!(q != r);
    assert!(q > r);
}

#[ensures(result.len() == N)]
#[ensures(result.thin() == p as *const T)]
pub fn unsize_mut<T, const N: usize>(p: *mut [T; N]) -> *mut [T] {
    p
}

// `str` and structs ending with a slice are also compared by address, then by length.
#[ensures(result == (p.addr_logic() == q.addr_logic() && metadata(p) == metadata(q)))]
pub fn str_eq(p: *const str, q: *const str) -> bool {
    p == q
}

pub struct Tail<T>(pub u32, pub [T]);

#[ensures(result == (p.addr_logic() < q.addr_logic()
    || p.addr_logic() == q.addr_logic() && metadata(p) < metadata(q)))]
pub fn tail_lt<T>(p: *const Tail<T>, q: *const Tail<T>) -> bool {
    p < q
}

// The `vec!` macro of the standard library initializes a `Box<MaybeUninit<[T; N]>>` in place.
extern crate creusot_std;
use creusot_std::prelude::*;

pub struct Even(u32);

impl Invariant for Even {
    #[logic(open(self), prophetic)]
    fn invariant(self) -> bool {
        pearlite! { self.0@ % 2 == 0 }
    }
}

#[ensures(result@.len() == 2)]
#[ensures(result@[0]@ == 2 && result@[1]@ == 3)]
pub fn literals() -> Vec<i32> {
    vec![2, 3]
}

// Elements that are not `Copy`
#[ensures(result@ == seq![x, y])]
pub fn generic<T>(x: T, y: T) -> Vec<T> {
    vec![x, y]
}

// The invariant of elements is checked and recovered
#[ensures(result@.len() == 2)]
pub fn invariant(x: Even) -> Vec<Even> {
    let v = vec![x, Even(4)];
    proof_assert! { v@[0].0@ % 2 == 0 };
    v
}

// Mutable borrows are not resolved too early, and eventually resolved
pub fn borrows() {
    let (mut a, mut b) = (1, 2);
    let mut v = vec![&mut a, &mut b];
    *v[0] = 10;
    drop(v);
    proof_assert! { a@ == 10 && b@ == 2 };
}

// The box is allocated before evaluating the elements, and is dropped uninitialized here
#[ensures(b ==> result@.len() == 0)]
#[ensures(!b ==> result@.len() == 2 && result@[1]@ == 3)]
pub fn early_return(b: bool) -> Vec<i32> {
    vec![1, if b { return Vec::new() } else { 3 }]
}

pub fn nested() {
    let v = vec![vec![1], vec![], vec![2, 3]];
    proof_assert! { v@.len() == 3 && v@[0]@[0]@ == 1 && v@[1]@.len() == 0 && v@[2]@[1]@ == 3 };
}

#[ensures(result@ == n@)]
pub fn in_loop(n: usize) -> usize {
    let mut i = 0;
    #[invariant(i@ <= n@)]
    #[variant(n@ - i@)]
    while i < n {
        let v = vec![i, 1];
        i = v[0] + v[1];
    }
    i
}

#[check(ghost)]
pub fn in_ghost() {
    let v = vec![1, 2];
    proof_assert! { v@.len() == 2 };
    ghost! {
        let w = vec![1];
        proof_assert! { w@.len() == 1 };
    };
}

// Type ascription and coercion of the elements
pub fn coercion() {
    let v: Vec<&[i32]> = vec![&[1, 2], &[]];
    proof_assert! { v@[0]@.len() == 2 && v@[1]@.len() == 0 };
}

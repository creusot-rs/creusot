extern crate creusot_std;
use creusot_std::prelude::*;

#[logic]
pub fn use_clone<T: Clone>(_: T) -> Int {
    0
}

#[check(terminates)]
pub fn sized<T>(_: &T) {}

pub trait EqLogic: Sized {
    #[logic]
    fn eq_logic(self, other: Self) -> bool;
}

pub trait Tr<P: Clone>: Sized {
    type A: EqLogic;

    #[logic]
    fn required(self) -> Int;

    // Other default functions can be called directly
    #[logic(open(self))]
    fn calls_self(self, n: Int) -> Int {
        self.required() + self.recursive(n)
    }

    // Sealed functions too
    #[logic(open, sealed)]
    fn sealed(self) -> Int {
        1
    }

    #[logic(open(self))]
    #[ensures(result == 1)]
    fn calls_sealed(self) -> Int {
        self.sealed()
    }

    #[logic(open(self))]
    #[variant(n)]
    #[ensures(n >= 0 ==> result == n)]
    fn recursive(self, n: Int) -> Int {
        if n <= 0 { 0 } else { self.recursive(n - 1) + 1 }
    }

    // These bounds do not come from `Self: Tr<P>`
    #[logic(open(self))]
    fn other_bounds<T: Clone>(self, x: T, y: P) -> Int
    where
        Self::A: Clone,
        Self: Clone,
    {
        use_clone(x) + use_clone(y) + use_clone(self)
    }

    #[check(terminates)]
    fn sized(&self) {
        sized(self)
    }

    // If the definition is open, it is checked in the impls
    #[logic(open)]
    fn open(self) -> Int {
        generic::<P, Self>(self)
    }

    // Bounds which are implied by `Self: Tr<P>` can be used
    #[logic(open(self))]
    fn implied_bounds(self, x: Self::A) -> bool {
        x.eq_logic(x)
    }

    // Non-terminating functions are not checked
    fn program(&self) {
        generic_program::<P, Self>(self)
    }
}

#[logic(open)]
pub fn generic<P: Clone, T: Tr<P>>(x: T) -> Int {
    x.required()
}

pub fn generic_program<P: Clone, T: Tr<P>>(x: &T) {
    x.program()
}

pub trait Lifetime<'a>: Sized {
    #[logic(open(self))]
    fn m1(x: &'a Self) -> Int {
        Self::m2(x)
    }

    #[logic(open(self))]
    fn m2(_: &'a Self) -> Int {
        0
    }
}

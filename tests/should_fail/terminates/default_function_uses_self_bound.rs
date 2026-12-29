extern crate creusot_std;
use creusot_std::prelude::*;

// The impls cannot see the definition of `m`, so it should not use `Self: Tr` to call `f`.
pub mod opaque {
    use super::*;

    pub trait Tr {
        #[logic(open(self))]
        #[ensures(false)]
        fn m() {
            f::<Self>()
        }
    }

    #[logic]
    #[ensures(false)]
    pub fn f<T: Tr + ?Sized>() {
        T::m()
    }
}

pub mod program {
    use super::*;

    pub trait Tr {
        #[check(terminates)]
        #[ensures(false)]
        fn m() {
            f::<Self>()
        }
    }

    #[check(terminates)]
    #[ensures(false)]
    pub fn f<T: Tr + ?Sized>() {
        T::m()
    }
}

// The contract of `m` depends on itself
pub mod contract {
    use super::*;

    pub trait Tr {
        #[check(terminates)]
        #[ensures(f::<Self>())]
        fn m() {}
    }

    #[logic(prophetic, open(self))]
    pub fn f<T: Tr + ?Sized>() -> bool {
        pearlite! { !T::m.postcondition((), ()) }
    }
}

pub mod direct {
    use super::*;

    pub trait Tr {
        #[logic(open(self))]
        #[ensures(false)]
        fn m1() {
            Self::m2()
        }

        #[logic(open(self))]
        #[ensures(false)]
        fn m2() {
            Self::m1()
        }
    }
}

// The impls cannot redefine `m1` and `m2`
pub mod sealed {
    use super::*;

    pub trait Tr {
        #[logic(open, sealed)]
        #[ensures(false)]
        fn m1() {
            Self::m2()
        }

        #[logic(open, sealed)]
        #[ensures(false)]
        fn m2() {
            Self::m1()
        }
    }
}

pub mod self_recursive {
    use super::*;

    pub trait Tr {
        #[logic(open(self))]
        #[ensures(false)]
        fn m() {
            Self::m()
        }

        #[logic(open)]
        #[ensures(false)]
        fn open() {
            Self::open()
        }

        #[check(terminates)]
        #[ensures(false)]
        fn program() {
            Self::program()
        }
    }
}

// `W<Self>: R` is proved with `Self: Tr`
pub mod where_clause {
    use super::*;

    pub trait R {
        #[logic]
        #[ensures(false)]
        fn r();
    }

    pub struct W<T: ?Sized>(Box<T>);

    pub trait Tr {
        #[logic(open(self))]
        #[ensures(false)]
        fn m1() {
            Self::m2()
        }

        #[logic(open(self))]
        #[ensures(false)]
        fn m2()
        where
            W<Self>: R,
        {
            <W<Self> as R>::r()
        }
    }

    impl<T: Tr + ?Sized> R for W<T> {
        #[logic]
        #[ensures(false)]
        fn r() {
            T::m1()
        }
    }
}

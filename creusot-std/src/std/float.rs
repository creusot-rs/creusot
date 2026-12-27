//! Specifications of `f32` and `f64`.
//!
//! In Creusot, we distinguish program and logic types for floating-point numbers. On the one hand,
//! the type [`f32`] (resp. [`f64`]) contains 2^32 (resp. 2^64) elements, all the bit patterns of
//! the single (resp. double) precision format. On the other hand, the type [`F32Logic`] (resp.
//! [`F64Logic`]) corresponds to the type used by Why3 and SMT solvers to reason about floating-point
//! numbers. It is identical to [`f32`] (resp. [`f64`]) for non-NaN values, but has only one NaN
//! value. The arithmetic of [`f32`] (resp. [`f64`]) is specified in terms of [`F32Logic`] (resp.
//! [`F64Logic`]).
//!
//! The strict order of [`f32`] in logic ([`PartialOrdLogic`]) is that of [`F32Logic`], which
//! coincides with the `<` of IEEE 754. However, `<=` is _not_ that of IEEE 754: it is defined as
//! `<` or equality, so it is reflexive (also on NaN), and `+0` and `-0` are not related by `<=`.
//! The equality of [`f32`] in logic is, like for every other type, the Leibniz equality (i.e., `+0`
//! is different from `-0`, and equality is reflexive even on NaNs).
#![cfg_attr(not(creusot), allow(unused_imports))]
use crate::{
    logic::{
        F32Logic, F64Logic,
        ops::{AddLogic, DivLogic, MulLogic, NegLogic, RemLogic, SubLogic},
    },
    prelude::*,
};
#[cfg(creusot)]
use core::ops::{
    Add, AddAssign, Div, DivAssign, Mul, MulAssign, Neg, Rem, RemAssign, Sub, SubAssign,
};

macro_rules! float_spec {
    (
        $float:ident, $logic:ident, $from:ident, $to:ident, $ext:ident, $bits:ty,
        $sign:literal, $exp:literal, $frac:literal, $zero:literal, $neg:literal, $from_bits:literal,
        $pos_zero:literal
    ) => {
        pub trait $ext {
            #[doc = concat!("The bits of this float, as [`", stringify!($float), "::to_bits`].")]
            #[logic]
            fn to_bits_logic(self) -> $bits;

            #[doc = concat!("The float with these bits, as [`", stringify!($float), "::from_bits`].")]
            #[logic]
            fn from_bits_logic(bits: $bits) -> Self;

            #[logic(law)]
            #[ensures($float::from_bits(x.to_bits()) == x)]
            fn from_to_bits(x: $float);

            #[logic(law)]
            #[ensures($float::from_bits(bits).to_bits() == bits)]
            fn to_from_bits(bits: $bits);

            /// The NaNs are the floats whose exponent bits are all set, and whose fraction is not
            /// zero.
            #[logic(law)]
            #[ensures($logic::$from(x).is_nan() ==
                (x.to_bits() & $exp == $exp && x.to_bits() & $frac != $zero))]
            fn nan_bits(x: $float);

            /// The negation flips the sign bit, also of NaNs.
            #[logic(law)]
            #[ensures((-x).to_bits() == x.to_bits() ^ $sign)]
            fn neg_bits(x: $float);
        }

        impl $ext for $float {
            #[logic(opaque)]
            fn to_bits_logic(self) -> $bits {
                dead
            }

            #[logic(opaque)]
            #[intrinsic($from_bits)]
            fn from_bits_logic(_: $bits) -> Self {
                dead
            }

            #[trusted]
            #[logic(law)]
            #[ensures($float::from_bits(x.to_bits()) == x)]
            fn from_to_bits(x: $float) {}

            #[trusted]
            #[logic(law)]
            #[ensures($float::from_bits(bits).to_bits() == bits)]
            fn to_from_bits(bits: $bits) {}

            #[trusted]
            #[logic(law)]
            #[ensures($logic::$from(x).is_nan() ==
                (x.to_bits() & $exp == $exp && x.to_bits() & $frac != $zero))]
            fn nan_bits(x: $float) {}

            #[trusted]
            #[logic(law)]
            #[ensures((-x).to_bits() == x.to_bits() ^ $sign)]
            fn neg_bits(x: $float) {}
        }

        impl AddLogic for $float {
            type Output = Self;
            /// Coincides with `+` in programs when the result is not a NaN.
            #[logic(opaque)]
            #[ensures($logic::$from(result) == $logic::$from(self) + $logic::$from(other))]
            fn add_logic(self, other: Self) -> Self {
                ($logic::$from(self) + $logic::$from(other)).$to()
            }
        }

        impl SubLogic for $float {
            type Output = Self;
            /// Coincides with `-` in programs when the result is not a NaN.
            #[logic(opaque)]
            #[ensures($logic::$from(result) == $logic::$from(self) - $logic::$from(other))]
            fn sub_logic(self, other: Self) -> Self {
                ($logic::$from(self) - $logic::$from(other)).$to()
            }
        }

        impl MulLogic for $float {
            type Output = Self;
            /// Coincides with `*` in programs when the result is not a NaN.
            #[logic(opaque)]
            #[ensures($logic::$from(result) == $logic::$from(self) * $logic::$from(other))]
            fn mul_logic(self, other: Self) -> Self {
                ($logic::$from(self) * $logic::$from(other)).$to()
            }
        }

        impl DivLogic for $float {
            type Output = Self;
            /// Coincides with `/` in programs when the result is not a NaN.
            #[logic(opaque)]
            #[ensures($logic::$from(result) == $logic::$from(self) / $logic::$from(other))]
            fn div_logic(self, other: Self) -> Self {
                ($logic::$from(self) / $logic::$from(other)).$to()
            }
        }

        impl RemLogic for $float {
            type Output = Self;
            /// Coincides with `%` in programs when the result is not a NaN.
            #[logic(opaque)]
            #[ensures($logic::$from(result) == $logic::$from(self) % $logic::$from(other))]
            fn rem_logic(self, other: Self) -> Self {
                ($logic::$from(self) % $logic::$from(other)).$to()
            }
        }

        impl NegLogic for $float {
            type Output = Self;
            #[doc = concat!("The negation of programs: it flips the sign bit, also of NaNs (see [`",
                stringify!($ext), "::neg_bits`]).")]
            #[logic]
            #[builtin($neg)]
            fn neg_logic(self) -> Self {
                dead
            }
        }

        #[doc = concat!("The order of [`", stringify!($logic), "`]. This is _not_ the order of ",
            "IEEE 754: `<=` is reflexive, also on NaN. The values +0 and -0 are incomparable.")]
        impl PartialOrdLogic for $float {
            #[logic(open, inline)]
            fn lt_log(self, other: Self) -> bool {
                $logic::$from(self) < $logic::$from(other)
            }

            #[logic]
            fn irreflexive(self) {}

            #[logic]
            fn transitive(x: Self, y: Self, z: Self) {}

            #[logic]
            fn le_lt_log(self, other: Self) {}
        }

        extern_spec! {
            impl $float {
                #[logic_alias($float::to_bits_logic)]
                fn to_bits(self) -> $bits;

                #[logic_alias($float::from_bits_logic)]
                fn from_bits(v: $bits) -> $float;

                #[logic_alias($logic::$from(self).is_nan())]
                fn is_nan(self) -> bool;

                #[logic_alias($logic::$from(self).is_infinite())]
                fn is_infinite(self) -> bool;

                #[logic_alias($logic::$from(self).is_finite())]
                fn is_finite(self) -> bool;

                #[check(ghost)]
                #[ensures(result == (self.to_bits() & $sign == $zero))]
                #[ensures(!self.is_nan() ==> result == $logic::$from(self).is_positive())]
                fn is_sign_positive(self) -> bool;

                #[check(ghost)]
                #[ensures(result == (self.to_bits() & $sign != $zero))]
                #[ensures(!self.is_nan() ==> result == $logic::$from(self).is_negative())]
                fn is_sign_negative(self) -> bool;

                #[check(ghost)]
                #[ensures(result.to_bits() == self.to_bits() & !$sign)]
                #[ensures($logic::$from(result) == $logic::$from(self).abs())]
                fn abs(self) -> $float;

                // The result is not specified when comparing `+0` and `-0`
                #[check(ghost)]
                #[ensures(self.is_nan() ==> $logic::$from(result) == $logic::$from(other))]
                #[ensures(other.is_nan() ==> $logic::$from(result) == $logic::$from(self))]
                #[ensures(!self.is_nan() && !other.is_nan() ==>
                    (result == self || result == other)
                    && $logic::$from(result).ieee_le($logic::$from(self))
                    && $logic::$from(result).ieee_le($logic::$from(other)))]
                fn min(self, other: $float) -> $float;

                #[check(ghost)]
                #[ensures(self.is_nan() ==> $logic::$from(result) == $logic::$from(other))]
                #[ensures(other.is_nan() ==> $logic::$from(result) == $logic::$from(self))]
                #[ensures(!self.is_nan() && !other.is_nan() ==>
                    (result == self || result == other)
                    && $logic::$from(self).ieee_le($logic::$from(result))
                    && $logic::$from(other).ieee_le($logic::$from(result)))]
                fn max(self, other: $float) -> $float;
            }

            impl Default for $float {
                #[check(ghost)]
                #[ensures(result == $pos_zero)]
                fn default() -> $float;
            }

            #[constant(eval)]
            const $float::NAN;

            #[constant(eval)]
            const $float::INFINITY;

            #[constant(eval)]
            const $float::NEG_INFINITY;

            #[constant(eval)]
            const $float::MIN;

            #[constant(eval)]
            const $float::MAX;

            #[constant(eval)]
            const $float::MIN_POSITIVE;

            #[constant(eval)]
            const $float::EPSILON;
        }

        float_spec!(@op $float, $logic, $from, Add, add, +, AddAssign, add_assign, +=);
        float_spec!(@op $float, $logic, $from, Sub, sub, -, SubAssign, sub_assign, -=);
        float_spec!(@op $float, $logic, $from, Mul, mul, *, MulAssign, mul_assign, *=);
        float_spec!(@op $float, $logic, $from, Div, div, /, DivAssign, div_assign, /=);
        float_spec!(@op $float, $logic, $from, Rem, rem, %, RemAssign, rem_assign, %=);

        #[cfg(feature = "std")]
        extern_spec! {
            impl $float {
                #[check(ghost)]
                #[ensures($logic::$from(result) == $logic::$from(self).floor())]
                fn floor(self) -> $float;

                #[check(ghost)]
                #[ensures($logic::$from(result) == $logic::$from(self).ceil())]
                fn ceil(self) -> $float;

                #[check(ghost)]
                #[ensures($logic::$from(result) == $logic::$from(self).trunc())]
                fn trunc(self) -> $float;

                #[check(ghost)]
                #[ensures($logic::$from(result) == $logic::$from(self).round())]
                fn round(self) -> $float;

                #[check(ghost)]
                #[ensures($logic::$from(result) == $logic::$from(self).round_ties_even())]
                fn round_ties_even(self) -> $float;

                #[check(ghost)]
                #[ensures($logic::$from(result) == $logic::$from(self).sqrt())]
                fn sqrt(self) -> $float;

                #[check(ghost)]
                #[ensures($logic::$from(result) ==
                    $logic::$from(self).mul_add($logic::$from(a), $logic::$from(b)))]
                fn mul_add(self, a: $float, b: $float) -> $float;
            }
        }

        extern_spec! {
            impl Neg for $float {
                #[ensures(result == -self)]
                fn neg(self) -> $float {
                    -self
                }
            }

            impl Neg for &$float {
                #[ensures(result == -*self)]
                fn neg(self) -> $float {
                    -*self
                }
            }
        }
    };
    (
        @op $float:ident, $logic:ident, $from:ident, $trait:ident, $method:ident, $op:tt,
        $assign_trait:ident, $assign_method:ident, $assign_op:tt
    ) => {
        extern_spec! {
            impl $trait<$float> for $float {
                #[ensures($logic::$from(result) == $logic::$from(self) $op $logic::$from(rhs))]
                fn $method(self, rhs: $float) -> $float {
                    self $op rhs
                }
            }

            impl $trait<&$float> for $float {
                #[ensures($logic::$from(result) == $logic::$from(self) $op $logic::$from(*rhs))]
                fn $method(self, rhs: &$float) -> $float {
                    self $op rhs
                }
            }

            impl $trait<$float> for &$float {
                #[ensures($logic::$from(result) == $logic::$from(*self) $op $logic::$from(rhs))]
                fn $method(self, rhs: $float) -> $float {
                    self $op rhs
                }
            }

            impl $trait<&$float> for &$float {
                #[ensures($logic::$from(result) == $logic::$from(*self) $op $logic::$from(*rhs))]
                fn $method(self, rhs: &$float) -> $float {
                    self $op rhs
                }
            }

            impl $assign_trait<$float> for $float {
                #[ensures($logic::$from(^self) == $logic::$from(*self) $op $logic::$from(rhs))]
                fn $assign_method(&mut self, rhs: $float) {
                    *self $assign_op rhs
                }
            }

            impl $assign_trait<&$float> for $float {
                #[ensures($logic::$from(^self) == $logic::$from(*self) $op $logic::$from(*rhs))]
                fn $assign_method(&mut self, rhs: &$float) {
                    *self $assign_op rhs
                }
            }
        }
    };
}

float_spec!(
    f32,
    F32Logic,
    from_f32,
    to_f32,
    F32Ext,
    u32,
    0x8000_0000u32,
    0x7f80_0000u32,
    0x007f_ffffu32,
    0u32,
    "creusot.float.Float32.neg",
    "f32_from_bits_logic",
    0.0f32
);
float_spec!(
    f64,
    F64Logic,
    from_f64,
    to_f64,
    F64Ext,
    u64,
    0x8000_0000_0000_0000u64,
    0x7ff0_0000_0000_0000u64,
    0x000f_ffff_ffff_ffffu64,
    0u64,
    "creusot.float.Float64.neg",
    "f64_from_bits_logic",
    0.0f64
);

extern_spec! {
    impl From<f32> for f64 {
        #[check(ghost)]
        #[ensures(F64Logic::from_f64(result) == F32Logic::from_f32(v).to_f64_logic())]
        fn from(v: f32) -> f64;
    }
}

macro_rules! from_int {
    ($float:ident, $logic:ident, $from:ident: $($int:ident)*) => {
        $(
            extern_spec! {
                impl From<$int> for $float {
                    #[check(ghost)]
                    #[ensures($logic::$from(result) == $logic::from_int(v@))]
                    fn from(v: $int) -> $float;
                }
            }
        )*
    };
}

from_int!(f32, F32Logic, from_f32: i8 i16 u8 u16);
from_int!(f64, F64Logic, from_f64: i8 i16 i32 u8 u16 u32);

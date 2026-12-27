//! Logical IEEE 754 floating-point numbers, as seen by Why3 and SMT solvers.
//! In particular, the types in this file have only one NaN value.
use crate::{
    logic::{
        ops::{AddLogic, DivLogic, MulLogic, NegLogic, RemLogic, SubLogic},
        real::Real,
    },
    prelude::*,
};

macro_rules! logic_float {
    (
        $logic:ident, $float:ty, $m:literal, $from:ident, $to:ident,
        $doc:literal, $to_int_saturating:literal, $rem:literal
    ) => {
        #[doc = concat!("The IEEE 754 ", $doc, " floats of Why3, where all the NaNs are merged.")]
        ///
        #[doc = concat!("Unlike [`", stringify!($float), "`], which has all the bit patterns of ",
            "the format (so that NaNs keep their sign and payload), this type has a single NaN: ",
            "two NaNs of this type are always equal. Use [`Self::", stringify!($from), "`] and ",
            "[`Self::", stringify!($to), "`] to convert between the two types.")]
        ///
        /// The arithmetic operations (`+`, `-`, `*`, `/`) round to nearest, ties to even.
        /// The comparisons of IEEE 754 are [`Self::ieee_eq`], [`Self::ieee_lt`] and
        /// [`Self::ieee_le`]. The order given by [`PartialOrdLogic`] is _not_ that of IEEE 754:
        /// `<=` is reflexive, also on NaN, and distinguishes `+0` and `-0`.
        #[builtin(concat!("creusot.float.", $m, "Logic.t"))]
        pub struct $logic;

        impl $logic {
            #[doc = concat!("The value of a [`", stringify!($float), "`], all NaNs being merged.")]
            #[logic]
            #[builtin(concat!("creusot.float.", $m, ".to_logic"))]
            pub fn $from(_: $float) -> Self {
                dead
            }

            #[doc = concat!("A [`", stringify!($float), "`] with this value.")]
            ///
            /// If this value is not a NaN, there is a single such float. Otherwise, the bits of
            /// the resulting NaN are unspecified.
            #[logic]
            #[builtin(concat!("creusot.float.", $m, ".from_logic"))]
            pub fn $to(self) -> $float {
                dead
            }

            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.is_nan"))]
            pub fn is_nan(self) -> bool {
                dead
            }

            /// Is this value neither infinite nor a NaN?
            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.t'isFinite"))]
            pub fn is_finite(self) -> bool {
                dead
            }

            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.is_infinite"))]
            pub fn is_infinite(self) -> bool {
                dead
            }

            /// Is this value `+0` or `-0`?
            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.is_zero"))]
            pub fn is_zero(self) -> bool {
                dead
            }

            /// Is the sign bit cleared? This is false for NaNs.
            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.is_positive"))]
            pub fn is_positive(self) -> bool {
                dead
            }

            /// Is the sign bit set? This is false for NaNs.
            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.is_negative"))]
            pub fn is_negative(self) -> bool {
                dead
            }

            /// The value of this float, rounded towards zero. Unspecified for infinities and NaNs.
            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.to_int (", $m, "Logic.RTZ)"))]
            pub fn to_int(self) -> Int {
                dead
            }

            /// The result of casting this float to an integer type whose bounds are `min` and `max`:
            /// it is rounded towards zero and saturated, and NaNs are converted to 0.
            #[logic(open)]
            #[intrinsic($to_int_saturating)]
            pub fn to_int_saturating(self, min: Int, max: Int) -> Int {
                if self.is_nan() {
                    0
                } else if self.is_infinite() {
                    if self.is_positive() { max } else { min }
                } else if self.to_int() < min {
                    min
                } else if self.to_int() > max {
                    max
                } else {
                    self.to_int()
                }
            }

            /// The float that is the closest to this integer, ties to even.
            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.of_int (", $m, "Logic.RNE)"))]
            pub fn from_int(_: Int) -> Self {
                dead
            }

            /// Absolute value
            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.abs"))]
            pub fn abs(self) -> Self {
                dead
            }

            /// Square root, rounded to the nearest float
            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.sqrt (", $m, "Logic.RNE)"))]
            pub fn sqrt(self) -> Self {
                dead
            }

            /// Fused multiply-add: `self * a + b`, with only one rounding
            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.fma (", $m, "Logic.RNE)"))]
            pub fn mul_add(self, a: Self, b: Self) -> Self {
                dead
            }

            /// Round to an integer, towards minus infinity
            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.roundToIntegral (", $m, "Logic.RTN)"))]
            pub fn floor(self) -> Self {
                dead
            }

            /// Round to an integer, towards plus infinity
            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.roundToIntegral (", $m, "Logic.RTP)"))]
            pub fn ceil(self) -> Self {
                dead
            }

            /// Round to an integer, towards zero
            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.roundToIntegral (", $m, "Logic.RTZ)"))]
            pub fn trunc(self) -> Self {
                dead
            }

            /// Round to the nearest integer, ties away from zero
            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.roundToIntegral (", $m, "Logic.RNA)"))]
            pub fn round(self) -> Self {
                dead
            }

            /// Round to the nearest integer, ties to even
            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.roundToIntegral (", $m, "Logic.RNE)"))]
            pub fn round_ties_even(self) -> Self {
                dead
            }

            /// Equality of IEEE 754: NaN is not equal to itself, and `+0` is equal to `-0`.
            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.eq"))]
            pub fn ieee_eq(self, _: Self) -> bool {
                dead
            }

            /// `<` of IEEE 754: false if one of the operands is a NaN.
            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.lt"))]
            pub fn ieee_lt(self, _: Self) -> bool {
                dead
            }

            /// `<=` of IEEE 754: false if one of the operands is a NaN.
            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.le"))]
            pub fn ieee_le(self, _: Self) -> bool {
                dead
            }
        }

        impl View for $logic {
            type ViewTy = Real;
            /// The value of this float. Unspecified for infinities and NaNs.
            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.t'real"))]
            fn view(self) -> Real {
                dead
            }
        }

        impl AddLogic for $logic {
            type Output = Self;
            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.add (", $m, "Logic.RNE)"))]
            fn add_logic(self, _: Self) -> Self {
                dead
            }
        }

        impl SubLogic for $logic {
            type Output = Self;
            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.sub (", $m, "Logic.RNE)"))]
            fn sub_logic(self, _: Self) -> Self {
                dead
            }
        }

        impl MulLogic for $logic {
            type Output = Self;
            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.mul (", $m, "Logic.RNE)"))]
            fn mul_logic(self, _: Self) -> Self {
                dead
            }
        }

        impl DivLogic for $logic {
            type Output = Self;
            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.div (", $m, "Logic.RNE)"))]
            fn div_logic(self, _: Self) -> Self {
                dead
            }
        }

        /// The remainder of the division truncated towards zero, as `%` in programs (or `fmod` in
        /// C). It has the sign of the dividend. This is _not_ the remainder of IEEE 754, which
        /// rounds the quotient to the nearest integer.
        impl RemLogic for $logic {
            type Output = Self;
            // The result is always exact: it is a multiple of the smallest of the units in the last
            // place of the operands, and its absolute value is smaller than that of both operands
            // (or equal to that of the dividend). Hence, its mantissa is small enough.
            #[trusted]
            #[logic(opaque)]
            #[intrinsic($rem)]
            #[ensures(self.is_nan() || other.is_nan() || self.is_infinite() || other.is_zero() ==>
                result.is_nan())]
            #[ensures(self.is_finite() && other.is_infinite() ==> result == self)]
            #[ensures(self.is_finite() && other.is_finite() && !other.is_zero() ==>
                result.is_finite()
                && result@ == self@ - other@ * Real::from_int((self@ / other@).truncate())
                && result.is_negative() == self.is_negative())]
            fn rem_logic(self, other: Self) -> Self {
                dead
            }
        }

        impl NegLogic for $logic {
            type Output = Self;
            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.neg"))]
            fn neg_logic(self) -> Self {
                dead
            }
        }

        #[doc = concat!("The logical partial order on [`", stringify!($logic), "`] is defined so that `<` exactly")]
        /// matches the IEEE 754 definition. However, a consequence of the peculiarities of
        /// IEEE 754 is that `<=` is **not** the same as in IEEE 754. In particular, it is
        /// reflexive, even on NaN (while IEEE 754 defines `NaN <= NaN` as false), and it makes
        /// `+0` and `-0` incomparable: `+0 <= -0` and `-0 <= +0` are both false, while IEEE 754
        /// defines both as true.
        impl PartialOrdLogic for $logic {
            #[logic]
            #[builtin(concat!("creusot.float.", $m, "Logic.lt"))]
            fn lt_log(self, _: Self) -> bool {
                dead
            }

            #[logic]
            fn irreflexive(self) {}

            #[logic]
            fn transitive(x: Self, y: Self, z: Self) {}

            #[logic]
            fn le_lt_log(self, other: Self) {}
        }
    };
}

logic_float!(
    F32Logic,
    f32,
    "Float32",
    from_f32,
    to_f32,
    "binary32",
    "f32_to_int_saturating",
    "f32_rem_logic"
);
logic_float!(
    F64Logic,
    f64,
    "Float64",
    from_f64,
    to_f64,
    "binary64",
    "f64_to_int_saturating",
    "f64_rem_logic"
);

impl F32Logic {
    /// Conversion to double precision, which is exact
    #[logic]
    #[builtin("ieee_float.FloatConverter.to_float64 (FloatConverter.RNE)")]
    pub fn to_f64_logic(self) -> F64Logic {
        dead
    }
}

impl F64Logic {
    /// Conversion to single precision, rounded to the nearest float
    #[logic]
    #[builtin("ieee_float.FloatConverter.to_float32 (FloatConverter.RNE)")]
    pub fn to_f32_logic(self) -> F32Logic {
        dead
    }
}

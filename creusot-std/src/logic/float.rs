//! Logical IEEE 754 floating-point numbers, as seen by Why3 and SMT solvers.
//! In particular, the types in this file have only one NaN value.
use crate::{
    logic::ops::{AddLogic, DivLogic, MulLogic, NegLogic, SubLogic},
    prelude::*,
};

macro_rules! logic_float {
    (
        $logic:ident, $float:ty, $m:literal, $from:ident, $to:ident,
        $doc:literal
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

logic_float!(F32Logic, f32, "Float32", from_f32, to_f32, "binary32");
logic_float!(F64Logic, f64, "Float64", from_f64, to_f64, "binary64");

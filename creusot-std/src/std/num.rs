#![allow(deprecated)] // core::$t::MIN, core::$t::MAX
use crate::{
    ghost::Plain,
    logic::ops::{
        AddLogic, BitAndLogic, BitOrLogic, BitXorLogic, MulLogic, NegLogic, NotLogic, ShlLogic,
        ShrLogic, SubLogic,
    },
    prelude::*,
};
use core::num::Wrapping;
// Resolve links like [`i8::add`] in the generated documentation
#[cfg(creusot)]
use crate::std::mem::size_of_logic;
#[cfg(creusot)]
use core::mem::size_of;
#[cfg(creusot)]
use core::ops::{
    Add, AddAssign, BitAnd, BitAndAssign, BitOr, BitOrAssign, BitXor, BitXorAssign, Div, DivAssign,
    Mul, MulAssign, Neg, Rem, RemAssign, Shl, ShlAssign, Shr, ShrAssign, Sub, SubAssign,
};

/// Trait for the nth bit of a bitvector in logic code.
pub trait NthBitLogic {
    /// The nth bit of a bitvector.
    /// In [`bitwise_proof`] mode, this is translated to [`nth`](https://www.why3.org/stdlib/bv.html#nth_188) in Why3.
    /// Otherwise this is an abstract function.
    #[logic]
    fn nth_bit(self, n: Int) -> bool;
}

macro_rules! mach_int {
    ($t:ty, $ty_nm:expr, $to_int:literal) => {
        extern_spec! {
            impl $t {
                #[check(ghost)]
                #[ensures(forall<i: u32> i@ < size_of_logic::<Self>() ==> result@[i@] == (self >> (Self::BITS - 8u32 * i - 8u32)) as u8)]
                fn to_be_bytes(self) -> [u8; size_of::<Self>()];

                #[check(ghost)]
                #[ensures(forall<i: u32> i@ < size_of_logic::<Self>() ==> result@[i@] == (self >> (8u32 * i)) as u8)]
                fn to_le_bytes(self) -> [u8; size_of::<Self>()];

                #[check(ghost)]
                #[ensures(forall<i: u32> i@ < size_of_logic::<Self>() ==> bytes@[i@] == (result >> (Self::BITS - 8u32 * i - 8u32)) as u8)]
                fn from_be_bytes(bytes: [u8; size_of::<Self>()]) -> Self;

                #[check(ghost)]
                #[ensures(forall<i: u32> i@ < size_of_logic::<Self>() ==> bytes@[i@] == (result >> (8u32 * i)) as u8)]
                fn from_le_bytes(bytes: [u8; size_of::<Self>()]) -> Self;
            }
        }

        impl View for $t {
            type ViewTy = Int;
            #[logic]
            #[builtin(concat!($ty_nm, $to_int))]
            fn view(self) -> Self::ViewTy {
                dead
            }
        }

        impl DeepModel for $t {
            type DeepModelTy = Int;
            #[logic(open, inline)]
            fn deep_model(self) -> Self::DeepModelTy {
                pearlite! { self@ }
            }
        }

        impl Plain for $t {
            #[trusted]
            #[ensures(*result == *snap)]
            #[check(ghost)]
            #[allow(unused_variables)]
            fn into_ghost(snap: Snapshot<Self>) -> Ghost<Self> {
                Ghost::conjure()
            }
        }

        extern_spec! {
            impl Default for $t {
                #[check(ghost)]
                #[ensures(result == 0 as $t)]
                fn default() -> $t { 0 }
            }

            impl Clone for $t {
                #[check(ghost)]
                #[ensures(result == *self)]
                fn clone(&self) -> $t {
                    *self
                }
            }

            #[constant(eval)]
            const $t::MIN;

            #[constant(eval)]
            const $t::MAX;

            #[constant(eval)]
            const $t::BITS;

            #[constant(eval)]
            const core::$t::MIN;

            #[constant(eval)]
            const core::$t::MAX;
        }

        impl AddLogic for $t {
            type Output = Self;
            #[logic]
            #[builtin(concat!($ty_nm, ".add"))]
            #[allow(unused_variables)]
            fn add_logic(self, other: Self) -> Self {
                dead
            }
        }

        impl SubLogic for $t {
            type Output = Self;
            #[logic]
            #[builtin(concat!($ty_nm, ".sub"))]
            #[allow(unused_variables)]
            fn sub_logic(self, other: Self) -> Self {
                dead
            }
        }

        impl MulLogic for $t {
            type Output = Self;
            #[logic]
            #[builtin(concat!($ty_nm, ".mul"))]
            #[allow(unused_variables)]
            fn mul_logic(self, other: Self) -> Self {
                dead
            }
        }

        impl NegLogic for $t {
            type Output = Self;
            #[logic]
            #[builtin(concat!($ty_nm, ".neg"))]
            fn neg_logic(self) -> Self {
                dead
            }
        }

        impl ShlLogic for $t {
            type Output = Self;
            #[logic]
            #[builtin(concat!($ty_nm, ".shl"))]
            #[allow(unused_variables)]
            fn shl_logic(self, other: Self) -> Self {
                dead
            }
        }

        impl ShrLogic for $t {
            type Output = Self;
            #[logic]
            #[builtin(concat!($ty_nm, ".shr"))]
            #[allow(unused_variables)]
            fn shr_logic(self, other: Self) -> Self {
                dead
            }
        }

        impl BitAndLogic for $t {
            type Output = Self;
            #[logic]
            #[builtin(concat!($ty_nm, ".bw_and"))]
            #[allow(unused_variables)]
            fn bitand_logic(self, other: Self) -> Self {
                dead
            }
        }

        impl BitOrLogic for $t {
            type Output = Self;
            #[logic]
            #[builtin(concat!($ty_nm, ".bw_or"))]
            #[allow(unused_variables)]
            fn bitor_logic(self, other: Self) -> Self {
                dead
            }
        }

        impl BitXorLogic for $t {
            type Output = Self;
            #[logic]
            #[builtin(concat!($ty_nm, ".bw_xor"))]
            #[allow(unused_variables)]
            fn bitxor_logic(self, other: Self) -> Self {
                dead
            }
        }

        impl NotLogic for $t {
            type Output = Self;
            #[logic]
            #[builtin(concat!($ty_nm, ".bw_not"))]
            #[allow(unused_variables)]
            fn not_logic(self) -> Self {
                dead
            }
        }

        impl NthBitLogic for $t {
            #[logic]
            #[builtin(concat!($ty_nm, ".nth"))]
            #[allow(unused_variables)]
            fn nth_bit(self, n: Int) -> bool {
                dead
            }
        }
    };
}

mach_int!(u8, "creusot.int.UInt8$BW$", ".t'int");
mach_int!(u16, "creusot.int.UInt16$BW$", ".t'int");
mach_int!(u32, "creusot.int.UInt32$BW$", ".t'int");
mach_int!(u64, "creusot.int.UInt64$BW$", ".t'int");
mach_int!(u128, "creusot.int.UInt128$BW$", ".t'int");
#[cfg(target_pointer_width = "64")]
mach_int!(usize, "creusot.int.UInt64$BW$", ".t'int");
#[cfg(target_pointer_width = "32")]
mach_int!(usize, "creusot.int.UInt32$BW$", ".t'int");
#[cfg(target_pointer_width = "16")]
mach_int!(usize, "creusot.int.UInt16$BW$", ".t'int");

mach_int!(i8, "creusot.int.Int8$BW$", ".to_int");
mach_int!(i16, "creusot.int.Int16$BW$", ".to_int");
mach_int!(i32, "creusot.int.Int32$BW$", ".to_int");
mach_int!(i64, "creusot.int.Int64$BW$", ".to_int");
mach_int!(i128, "creusot.int.Int128$BW$", ".to_int");
#[cfg(target_pointer_width = "64")]
mach_int!(isize, "creusot.int.Int64$BW$", ".to_int");
#[cfg(target_pointer_width = "32")]
mach_int!(isize, "creusot.int.Int32$BW$", ".to_int");
#[cfg(target_pointer_width = "16")]
mach_int!(isize, "creusot.int.Int16$BW$", ".to_int");

/// Adds specifications for checked, wrapping, saturating, and overflowing operations on the given
/// integer type
macro_rules! spec_type {
    ($signed:tt $type:ty) => {
        // Specify addition, subtraction and multiplication
        spec_op_common! {$type}
        spec_impl_common! {$type}
        spec_div_rem! {$type}
        spec_bits! {$type}
        spec_shifts! {$signed $type}

        extern_spec! {
            impl $type {
                #[allow(dead_code)]
                #[check(ghost)]
                #[ensures(result == -self)]
                fn wrapping_neg(self) -> $type;
            }
        }

        // Specify division separately, because it has the additional precondition that the divisor
        // is non-zero. Overflow on division can only occur on signed types and only when computing
        // `$type::MIN / -1`.
        extern_spec! {
            impl $type {
                #[allow(dead_code)]
                #[check(ghost)]
                // Returns `None` iff the divisor is zero or the division overflows
                #[ensures((result == None) == (rhs@ == 0 || (self@ == $type::MIN@ && rhs@ == -1)))]
                // Else, returns the result of the division
                #[ensures(forall<r: $type> result == Some(r) ==> r@ == self@ / rhs@)]
                fn checked_div(self, rhs: $type) -> Option<$type>;

                #[allow(dead_code)]
                #[check(ghost)]
                // Panics if the divisor is zero
                #[requires(rhs@ != 0)]
                // Returns `self` if the division overflows
                #[ensures((self@ == $type::MIN@ && rhs@ == -1) ==> result@ == self@)]
                // Else, returns the result of the division
                #[ensures((self@ == $type::MIN@ && rhs@ == -1) || result@ == self@ / rhs@)]
                fn wrapping_div(self, rhs: $type) -> $type;

                #[allow(dead_code)]
                #[check(ghost)]
                // Panics if the divisor is zero
                #[requires(rhs@ != 0)]
                // Returns `$type::MAX` in the one case where the division overflows
                #[ensures((self@ == $type::MIN@ && rhs@ == -1 && result@ == $type::MAX@) || result@ == self@ / rhs@)]
                fn saturating_div(self, rhs: $type) -> $type;

                #[allow(dead_code)]
                #[check(ghost)]
                // Panics if the divisor is zero
                #[requires(rhs@ != 0)]
                // Returns `self` if the division overflows
                #[ensures((self@ == $type::MIN@ && rhs@ == -1) ==> result.0@ == self@)]
                // Else, returns the result of the division
                #[ensures((self@ == $type::MIN@ && rhs@ == -1) || result.0@ == self@ / rhs@)]
                // Overflow only occurs when computing `$type::MIN / -1`
                #[ensures(result.1 == (self@ == $type::MIN@ && rhs@ == -1))]
                fn overflowing_div(self, rhs: $type) -> ($type, bool);
            }
        }
    };
}

pub trait NumExt {
    #[logic]
    fn leading_zeros_logic(self) -> u32;

    #[logic]
    fn trailing_zeros_logic(self) -> u32;

    #[logic]
    fn leading_ones_logic(self) -> u32;

    #[logic]
    fn trailing_ones_logic(self) -> u32;
}

macro_rules! spec_unsigned {
    ($type:ty) => {
        spec_type!(unsigned $type);

        impl NumExt for $type {
            #[logic(opaque)]
            #[trusted]
            #[ensures(result <= $type::BITS)]
            #[ensures((result != $type::BITS) == (self >> ($type::BITS - result - 1u32) == 1 as $type))]
            #[ensures((result == $type::BITS) == (self == 0 as $type))]
            fn leading_zeros_logic(self) -> u32 {
                dead
            }

            #[logic(opaque)]
            #[trusted]
            #[ensures(result <= $type::BITS)]
            #[ensures((result != $type::BITS) == (self << ($type::BITS - result - 1u32) == (1 as $type) << ($type::BITS - 1u32)))]
            #[ensures((result == $type::BITS) == (self == 0 as $type))]
            fn trailing_zeros_logic(self) -> u32 {
                dead
            }

            #[logic(opaque)]
            #[trusted]
            #[ensures(result <= $type::BITS)]
            #[ensures((result != $type::BITS) == (!self >> ($type::BITS - result - 1u32) == 1 as $type))]
            #[ensures((result == $type::BITS) == (self == $type::MAX))]
            fn leading_ones_logic(self) -> u32 {
                dead
            }

            #[logic(opaque)]
            #[trusted]
            #[ensures(result <= $type::BITS)]
            #[ensures((result != $type::BITS) == (!self << ($type::BITS - result - 1u32) == (1 as $type) << ($type::BITS - 1u32)))]
            #[ensures((result == $type::BITS) == (self == $type::MAX))]
            fn trailing_ones_logic(self) -> u32 {
                dead
            }
        }

        extern_spec! {
            impl $type {
                    #[check(ghost)]
                    #[ensures(if self == 0 as $type { result == (self == 0 as $type) } else { result == (self@ % rhs@ == 0) })]
                    fn is_multiple_of(self, rhs: Self) -> bool;

                    #[check(ghost)]
                    #[ensures(result == (self != 0 as $type && self & (self - 1 as $type) == 0 as $type))]
                    fn is_power_of_two(self) -> bool;

                    #[check(ghost)]
                    #[logic_alias($type::leading_zeros_logic)]
                    fn leading_zeros(self) -> u32;

                    #[check(ghost)]
                    #[logic_alias($type::trailing_zeros_logic)]
                    fn trailing_zeros(self) -> u32;

                    #[check(ghost)]
                    #[logic_alias($type::leading_ones_logic)]
                    fn leading_ones(self) -> u32;

                    #[check(ghost)]
                    #[logic_alias($type::trailing_ones_logic)]
                    fn trailing_ones(self) -> u32;
            }
        }

        spec_div_rem!{@nz Div, div, /, $type, $type, $type}
        spec_div_rem!{@nz Rem, rem, %, $type, $type, $type}
    };
}

/// Adds specifications for checked, wrapping, saturating, and overflowing versions of the given
/// operation on the given type. This only works for operations that have no additional pre- or
/// postconditions.
macro_rules! spec_op_common {
    ($type:ty) => {
        spec_op_common!{$type, +, checked_add, wrapping_add, saturating_add, overflowing_add, unchecked_add}
        spec_op_common!{$type, -, checked_sub, wrapping_sub, saturating_sub, overflowing_sub, unchecked_sub}
        spec_op_common!{$type, *, checked_mul, wrapping_mul, saturating_mul, overflowing_mul, unchecked_mul}
    };
    (
        $type:ty,
        $op:tt,
        $checked:ident,
        $wrapping:ident,
        $saturating:ident,
        $overflowing:ident,
        $unchecked:ident
    ) => {
        extern_spec! {
            impl $type {
                // Checked: performs the operation on `Int`, returns `Some` if the result is between
                // `$type::MIN` and `$type::MAX`, or `None` if the result cannot be represented by
                // `$type`
                #[allow(dead_code)]
                #[check(ghost)]
                // Returns `None` iff the result is out of range
                #[ensures(
                    (result == None)
                    == ((self@ $op rhs@) < $type::MIN@ || (self@ $op rhs@) > $type::MAX@)
                )]
                // Returns `Some(result)` if the result is in range
                #[ensures(forall<r: $type> result == Some(r) ==> r@ == (self@ $op rhs@))]
                fn $checked(self, rhs: $type) -> Option<$type>;

                // Wrapping: performs the operation on `Int` and converts back to `$type`
                #[allow(dead_code)]
                #[check(ghost)]
                #[ensures(result == self $op rhs)]
                fn $wrapping(self, rhs: $type) -> $type;

                // Saturating: performs the operation on `Int` and clamps the result between
                // `$type::MIN` and `$type::MAX`
                #[allow(dead_code)]
                #[check(ghost)]
                // Returns the result if it is in range
                #[ensures(
                    (self@ $op rhs@) >= $type::MIN@ && (self@ $op rhs@) <= $type::MAX@
                    ==> result@ == (self@ $op rhs@)
                )]
                // Returns the nearest bound if the result is out of range
                #[ensures((self@ $op rhs@) < $type::MIN@ ==> result@ == $type::MIN@)]
                #[ensures((self@ $op rhs@) > $type::MAX@ ==> result@ == $type::MAX@)]
                fn $saturating(self, rhs: $type) -> $type;

                // Overflowing: performs the operation on `Int` and converts back to `$type`, and
                // indicates whether an overflow occurred
                #[allow(dead_code)]
                #[check(ghost)]
                // Returns the result if it is in range
                #[ensures(
                    (self@ $op rhs@) >= $type::MIN@ && (self@ $op rhs@) <= $type::MAX@
                    ==> result.0@ == (self@ $op rhs@)
                )]
                // Returns the result shifted by a multiple of the type's range if it is out of
                // range. For addition and subtraction, `k` (qualified over below) will always be 1
                // or -1, but the verifier is able to deduce that.
                #[ensures(
                    exists<k: Int> result.0@ == (self@ $op rhs@) + k * ($type::MAX@ - $type::MIN@ + 1)
                )]
                // Overflow occurred iff the result is out of range
                #[ensures(
                    result.1 == ((self@ $op rhs@) < $type::MIN@ || (self@ $op rhs@) > $type::MAX@)
                )]
                fn $overflowing(self, rhs: $type) -> ($type, bool);

                #[check(ghost)]
                #[requires($type::MIN@ <= self@ $op rhs@ && self@ $op rhs@ <= $type::MAX@)]
                #[ensures(result@ == self@ $op rhs@)]
                unsafe fn $unchecked(self, rhs: $type) -> $type;
            }
        }
    };
}

macro_rules! spec_impl_common {
    ($type:ty) => {
        spec_impl_common!{Add, add, +, AddAssign, add_assign, +=, $type}
        spec_impl_common!{Sub, sub, -, SubAssign, sub_assign, -=, $type}
        spec_impl_common!{Mul, mul, *, MulAssign, mul_assign, *=, $type}
    };
    ($op_trait:ident, $op_method:ident, $op:tt, $op_assign_trait:ident, $op_assign_method:ident, $op_assign:tt, $type:ty) => {
        spec_impl_common!{@ $op_trait, $op_method, $op, $type, $type, $type}
        spec_impl_common!{@ $op_trait, $op_method, $op, $type, $type, &$type}
        spec_impl_common!{@ $op_trait, $op_method, $op, $type, &$type, $type}
        spec_impl_common!{@ $op_trait, $op_method, $op, $type, &$type, &$type}
        spec_impl_common!{@assign $op_assign_trait, $op_assign_method, $op_assign, $op, $type, $type}
        spec_impl_common!{@assign $op_assign_trait, $op_assign_method, $op_assign, $op, $type, &$type}
    };
    (@ $op_trait:ident, $op_method:ident, $op:tt, $type:ty, $lhs:ty, $rhs:ty) => {
        extern_spec! {
            impl $op_trait<$rhs> for $lhs {
                #[requires($type::MIN@ <= self@ $op rhs@ && self@ $op rhs@ <= $type::MAX@)]
                #[ensures(result@ == self@ $op rhs@)]
                fn $op_method(self, rhs: $rhs) -> $type {
                    self $op rhs
                }
            }
        }
    };
    (@assign $op_assign_trait:ident, $op_assign_method:ident, $op_assign:tt, $op:tt, $type:ty, $rhs:ty) => {
        extern_spec! {
            impl $op_assign_trait<$rhs> for $type {
                #[requires($type::MIN@ <= self@ $op rhs@ && self@ $op rhs@ <= $type::MAX@)]
                #[ensures((^self)@ == self@ $op rhs@)]
                fn $op_assign_method(&mut self, rhs: $rhs) {
                    *self $op_assign rhs
                }
            }
        }
    }
}

macro_rules! spec_div_rem {
    ($type:ty) => {
        spec_div_rem!{@ Div, div, /, $type}
        spec_div_rem!{@ Rem, rem, %, $type}
        spec_div_rem!{@assign DivAssign, div_assign, /=, /, $type}
        spec_div_rem!{@assign RemAssign, rem_assign, %=, %, $type}
    };
    (@ $divrem_trait:ident, $divrem_method:ident, $op:tt, $type:ty) => {
        spec_div_rem!{@ $divrem_trait, $divrem_method, $op, $type, $type, $type}
        spec_div_rem!{@ $divrem_trait, $divrem_method, $op, $type, $type, &$type}
        spec_div_rem!{@ $divrem_trait, $divrem_method, $op, $type, &$type, $type}
        spec_div_rem!{@ $divrem_trait, $divrem_method, $op, $type, &$type, &$type}
    };
    (@ $divrem_trait:ident, $divrem_method:ident, $op:tt, $type:ty, $lhs:ty, $rhs:ty) => {
        extern_spec! {
            impl $divrem_trait<$rhs> for $lhs {
                #[requires(rhs@ != 0)]
                #[requires(!(self@ == $type::MIN@ && rhs@ == -1))]
                #[ensures(result@ == self@ $op rhs@)]
                fn $divrem_method(self, rhs: $rhs) -> $type {
                    self $op rhs
                }
            }
        }
    };
    (@nz $divrem_trait:ident, $divrem_method:ident, $op:tt, $type:ty, $lhs:ty, $rhs:ty) => {
        extern_spec! {
            impl $divrem_trait<NonZero<$rhs>> for $lhs {
                // This has to be trusted because it's implemented by calling into an intrinsic
                // that only has `Copy` bound which is not sufficient to specify the precondition.
                #[requires(!(self@ == $type::MIN@ && rhs@ == -1))]
                #[ensures(result@ == self@ $op rhs@)]
                fn $divrem_method(self, rhs: NonZero<$rhs>) -> $type;
            }
        }
    };
    (@assign $divrem_assign_trait:ident, $divrem_assign_method:ident, $op_assign:tt, $op:tt, $type:ty) => {
        spec_div_rem!{@assign $divrem_assign_trait, $divrem_assign_method, $op_assign, $op, $type, $type}
        spec_div_rem!{@assign $divrem_assign_trait, $divrem_assign_method, $op_assign, $op, $type, &$type}
    };
    (@assign $divrem_assign_trait:ident, $divrem_assign_method:ident, $op_assign:tt, $op:tt, $type:ty, $rhs:ty) => {
        extern_spec! {
            impl $divrem_assign_trait<$rhs> for $type {
                #[requires(rhs@ != 0)]
                #[requires(!(*self == $type::MIN && rhs@ == -1))]
                #[ensures((^self)@ == self@ $op rhs@)]
                fn $divrem_assign_method(&mut self, rhs: $rhs) {
                    *self $op_assign rhs
                }
            }
        }
    };
}

macro_rules! spec_bits {
    ($type:ty) => {
        spec_bits! {$type, &, BitAnd, bitand, BitAndAssign, bitand_assign}
        spec_bits! {$type, |, BitOr, bitor, BitOrAssign, bitor_assign}
        spec_bits! {$type, ^, BitXor, bitxor, BitXorAssign, bitxor_assign}
    };
    ($type:ty, $op:tt, $tr:ident, $f:ident, $tr_assign:ident, $f_assign: ident) => {
        extern_spec! {
            impl $tr for $type {
                #[check(ghost)]
                #[ensures(result == self $op rhs)]
                fn $f(self, rhs: $type) -> $type {
                    self $op rhs
                }
            }

            impl $tr for &$type {
                #[check(ghost)]
                #[ensures(result == *self $op *rhs)]
                fn $f(self, rhs: &$type) -> $type {
                    *self $op *rhs
                }
            }

            impl $tr<&$type> for $type {
                #[check(ghost)]
                #[ensures(result == self $op *rhs)]
                fn $f(self, rhs: &$type) -> $type {
                    self $op *rhs
                }
            }

            impl $tr<$type> for &$type {
                #[check(ghost)]
                #[ensures(result == *self $op rhs)]
                fn $f(self, rhs: $type) -> $type {
                    *self $op rhs
                }
            }

            impl $tr_assign for $type {
                #[check(ghost)]
                #[ensures(^self == *self $op rhs)]
                fn $f_assign(&mut self, rhs: $type) {
                    *self = *self $op rhs
                }
            }

            impl $tr_assign<&$type> for $type {
                #[check(ghost)]
                #[ensures(^self == *self $op *rhs)]
                fn $f_assign(&mut self, rhs: &$type) {
                    *self = *self $op *rhs
                }
            }
        }
    };
}

macro_rules! spec_shifts {
    ($signed:tt $type:ty) => {
        spec_shifts! {$type, u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize}
        spec_shifts! {@shr $signed $type}
        spec_shifts! {
            @inherent $type, <<, unchecked_shl, wrapping_shl, unbounded_shl,
            { 0 }, { 0u8 as $type }
        }
    };
    ($type:ty, $($rhs:ty)*) => {
        $(spec_shifts! {$type, $rhs, >>, Shr, shr, ShrAssign, shr_assign})*
        $(spec_shifts! {$type, $rhs, <<, Shl, shl, ShlAssign, shl_assign})*
    };
    (@shr signed $type:ty) => {
        spec_shifts! {
            @inherent $type, >>, unchecked_shr, wrapping_shr, unbounded_shr,
            { self >> (Self::BITS - 1) }, { self >> (Self::BITS - 1u32) }
        }
    };
    (@shr unsigned $type:ty) => {
        spec_shifts! {
            @inherent $type, >>, unchecked_shr, wrapping_shr, unbounded_shr,
            { 0 }, { 0 as $type }
        }
    };
    (@inherent $type:ty, $op:tt, $unc:ident, $w:ident, $ub:ident, {$($ubp:tt)*}, {$($ubl:tt)*}) => {
        extern_spec! {
            impl $type {
                #[check(ghost)]
                #[requires(rhs < Self::BITS)]
                #[ensures(result == self $op rhs)]
                unsafe fn $unc(self, rhs: u32) -> Self;

                #[check(ghost)]
                #[ensures(result == self $op (rhs & (Self::BITS - 1u32)))]
                #[bitwise_proof]
                fn $w(self, rhs: u32) -> Self {
                    unsafe { self.$unc(rhs & (Self::BITS - 1)) }
                }

                #[check(ghost)]
                #[ensures(result == if rhs < Self::BITS { self $op rhs } else { $($ubl)* })]
                fn $ub(self, rhs: u32) -> Self {
                    if rhs < Self::BITS {
                        unsafe { self.$unc(rhs) }
                    } else {
                        $($ubp)*
                    }
                }
            }
        }
    };
    ($type:ty, $rhs:ty, $op:tt, $tr:ident, $f:ident, $tr_assign:ident, $f_assign:ident) => {
        extern_spec! {
            impl $tr<$rhs> for $type {
                #[requires((0usize as $rhs) <= rhs && rhs <= ($type::BITS - 1u32) as $rhs)]
                #[ensures(result == self $op rhs)]
                fn $f(self, rhs: $rhs) -> $type {
                    self $op rhs
                }
            }

            impl $tr<&$rhs> for $type {
                #[requires((0usize as $rhs) <= *rhs && *rhs <= ($type::BITS - 1u32) as $rhs)]
                #[ensures(result == self $op *rhs)]
                fn $f(self, rhs: &$rhs) -> $type {
                    self $op *rhs
                }
            }

            impl $tr<$rhs> for &$type {
                #[requires((0usize as $rhs) <= rhs && rhs <= ($type::BITS - 1u32) as $rhs)]
                #[ensures(result == *self $op rhs)]
                fn $f(self, rhs: $rhs) -> $type {
                    *self $op rhs
                }
            }

            impl $tr<&$rhs> for &$type {
                #[requires((0usize as $rhs) <= *rhs && *rhs <= ($type::BITS - 1u32) as $rhs)]
                #[ensures(result == *self $op *rhs)]
                fn $f(self, rhs: &$rhs) -> $type {
                    *self $op *rhs
                }
            }

            impl $tr_assign<$rhs> for $type {
                #[requires((0usize as $rhs) <= rhs && rhs <= ($type::BITS - 1u32) as $rhs)]
                #[ensures(^self == *self $op rhs)]
                fn $f_assign(&mut self, rhs: $rhs) {
                    *self = *self $op rhs
                }
            }

            impl $tr_assign<&$rhs> for $type {
                #[requires((0usize as $rhs) <= *rhs && *rhs <= ($type::BITS - 1u32) as $rhs)]
                #[ensures(^self == *self $op *rhs)]
                fn $f_assign(&mut self, rhs: &$rhs) {
                    *self = *self $op *rhs
                }
            }
        }
    };
}

/// Adds specifications for the abs_diff operation on the given pair of signed
/// and unsigned integer types
macro_rules! spec_abs_diff {
    ($unsigned:ty, $signed:ty) => {
        extern_spec! {
            impl $unsigned {
                #[allow(dead_code)]
                #[check(ghost)]
                #[ensures(result@ == self@.abs_diff(other@))]
                fn abs_diff(self, other: $unsigned) -> $unsigned;
            }

            impl $signed {
                #[allow(dead_code)]
                #[check(ghost)]
                #[ensures(result@ == self@.abs_diff(other@))]
                fn abs_diff(self, other: $signed) -> $unsigned;

                #[allow(dead_code)]
                #[check(ghost)]
                #[ensures(result == (self@ > 0))]
                fn is_positive(self) -> bool;

                #[allow(dead_code)]
                #[check(ghost)]
                #[ensures(result == (self@ < 0))]
                fn is_negative(self) -> bool;

                #[allow(dead_code)]
                #[check(ghost)]
                #[ensures(self@ >= 0 ==> result@ == self@)]
                #[ensures(self@ < 0 ==> result@ == -self@)]
                fn unsigned_abs(self) -> $unsigned;

                #[allow(dead_code)]
                #[check(ghost)]
                #[ensures(self@ > 0 ==> result@ == 1)]
                #[ensures(self@ == 0 ==> result@ == 0)]
                #[ensures(self@ < 0 ==> result@ == -1)]
                fn signum(self) -> Self;

                #[allow(dead_code)]
                #[check(ghost)]
                #[requires(self@ != Self::MIN@)]
                #[ensures(self@ >= 0 ==> result@ == self@)]
                #[ensures(self@ < 0 ==> result@ == -self@)]
                fn abs(self) -> Self;
            }

            impl TryFrom<$signed> for $unsigned {
                #[check(ghost)]
                #[ensures(match result { Ok(val) => val@ == value@, Err(_) => value@ < 0 })]
                fn try_from(value: $signed) -> Result<Self, core::num::TryFromIntError>;
            }

            impl TryFrom<$unsigned> for $signed {
                #[check(ghost)]
                #[ensures(match result { Ok(val) => val@ == value@, Err(_) => value@ > Self::MAX@ })]
                fn try_from(value: $unsigned) -> Result<Self, core::num::TryFromIntError>;
            }
        }
    };
}

spec_bits!(bool);

spec_unsigned!(u8);
spec_unsigned!(u16);
spec_unsigned!(u32);
spec_unsigned!(u64);
spec_unsigned!(u128);
spec_unsigned!(usize);

spec_type!(signed i8);
spec_type!(signed i16);
spec_type!(signed i32);
spec_type!(signed i64);
spec_type!(signed i128);
spec_type!(signed isize);

spec_abs_diff!(u8, i8);
spec_abs_diff!(u16, i16);
spec_abs_diff!(u32, i32);
spec_abs_diff!(u64, i64);
spec_abs_diff!(u128, i128);
spec_abs_diff!(usize, isize);

macro_rules! spec_shifts_logic {
    ($lhs:ty | $rhs:ty) => {
        impl ShlLogic<$rhs> for $lhs {
            type Output = $lhs;

            #[logic(open, inline)]
            fn shl_logic(self, rhs: $rhs) -> $lhs {
                self << rhs as $lhs
            }
        }

        impl ShrLogic<$rhs> for $lhs {
            type Output = $lhs;

            #[logic(open, inline)]
            fn shr_logic(self, rhs: $rhs) -> $lhs {
                self >> rhs as $lhs
            }
        }
    };
    ($($prev:ty,)* | $cur:ty | ) => { $(spec_shifts_logic!($cur | $prev);)* };
    ($($prev:ty,)* | $cur:ty | $nexth:ty, $($nextq:ty,)*) => {
        $(spec_shifts_logic!($cur | $prev);)*
        spec_shifts_logic!($cur | $nexth);
        $(spec_shifts_logic!($cur | $nextq);)*

        spec_shifts_logic!($($prev,)* $cur, | $nexth | $($nextq,)*);
    };
}

spec_shifts_logic!(|u8| u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize,);

#[cfg(feature = "nightly")]
use core::num::{NonZero, ZeroablePrimitive};

#[cfg(feature = "nightly")]
impl<T: ZeroablePrimitive + View> View for NonZero<T> {
    type ViewTy = T::ViewTy;
    #[logic(open, inline)]
    fn view(self) -> Self::ViewTy {
        self.get_logic().view()
    }
}

#[cfg(feature = "nightly")]
impl<T: ZeroablePrimitive + DeepModel> DeepModel for NonZero<T> {
    type DeepModelTy = T::DeepModelTy;
    #[logic(open, inline)]
    fn deep_model(self) -> Self::DeepModelTy {
        self.get_logic().deep_model()
    }
}

#[cfg(feature = "nightly")]
impl<T: ZeroablePrimitive + Plain + View<ViewTy = Int>> Plain for NonZero<T> {
    #[check(ghost)]
    fn into_ghost(_snap: Snapshot<Self>) -> Ghost<Self> {
        ghost! {
            unsafe { Self::new_unchecked(*snapshot!(_snap.get_logic()).into_ghost()) }
        }
    }
}

#[cfg(feature = "nightly")]
impl<T: ZeroablePrimitive + View<ViewTy = Int>> Invariant for NonZero<T> {
    #[logic(open, prophetic)]
    fn invariant(self) -> bool {
        pearlite! {
            self@ != 0 &&
            inv(self.get_logic()) // This is always trivially true, but needed to prove into_ghost generically.
        }
    }
}

#[cfg(creusot)]
pub trait NonZeroExt {
    type Inner;

    #[logic]
    fn get_logic(self) -> Self::Inner;
}

#[cfg(creusot)]
impl<T: ZeroablePrimitive> NonZeroExt for NonZero<T> {
    type Inner = T;

    #[builtin("identity")]
    #[logic]
    fn get_logic(self) -> Self::Inner {
        dead
    }
}

extern_spec! {
    impl<T: ZeroablePrimitive> NonZero<T> {
        #[ensures(result == self.get_logic())]
        #[check(ghost)]
        fn get(self) -> T;
    }

    impl<T: ZeroablePrimitive + View<ViewTy = Int>> NonZero<T> {
        #[ensures(match result {
            None => n@ == 0,
            Some(nz) => n@ != 0 && nz.get_logic() == n,
        })]
        #[check(ghost)]
        fn new(n: T) -> Option<Self>;

        #[requires(n@ != 0)]
        #[ensures(result.get_logic() == n)]
        #[check(ghost)]
        unsafe fn new_unchecked(n: T) -> Self;
    }
}

impl<T: DeepModel> DeepModel for Wrapping<T> {
    type DeepModelTy = Wrapping<T::DeepModelTy>;

    #[logic(open, inline)]
    fn deep_model(self) -> Self::DeepModelTy {
        pearlite! { Wrapping(self.0.deep_model()) }
    }
}

macro_rules! spec_wrapping {
    ($($type:ty)*) => {$(
        extern_spec! {
            impl Add<Wrapping<$type>> for Wrapping<$type> {
                #[check(ghost)]
                #[ensures(result.0 == self.0 + rhs.0)]
                fn add(self, rhs: Wrapping<$type>) -> Wrapping<$type> {
                    Wrapping(self.0.wrapping_add(rhs.0))
                }
            }

            impl Sub<Wrapping<$type>> for Wrapping<$type> {
                #[ensures(result.0 == self.0 - rhs.0)]
                fn sub(self, rhs: Wrapping<$type>) -> Wrapping<$type> {
                    Wrapping(self.0.wrapping_sub(rhs.0))
                }
            }

            impl Mul<Wrapping<$type>> for Wrapping<$type> {
                #[ensures(result.0 == self.0 * rhs.0)]
                fn mul(self, rhs: Wrapping<$type>) -> Wrapping<$type> {
                    Wrapping(self.0.wrapping_mul(rhs.0))
                }
            }

            impl Neg for Wrapping<$type> {
                #[check(ghost)]
                #[ensures(result.0 == -self.0)]
                fn neg(self) -> Wrapping<$type> {
                    Wrapping(self.0.wrapping_neg())
                }
            }
        }
    )*};
}

spec_wrapping!(u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize);

impl DeepModel for core::num::ParseIntError {
    type DeepModelTy = Self;

    #[logic(open, inline)]
    fn deep_model(self) -> Self::DeepModelTy {
        self
    }
}

#[cfg(not(feature = "nightly"))]
mod impls {
    use creusot_std::{ghost::Plain, prelude::*};
    use std::num::NonZero;
    macro_rules! non_zero_impls {
        ($($t:ty)*) => {
            $(
                impl View for NonZero<$t> {
                    type ViewTy = Int;
                }

                impl DeepModel for NonZero<$t> {
                    type DeepModelTy = Int;
                }

                impl Plain for NonZero<$t> {
                    fn into_ghost(_: Snapshot<Self>) -> Ghost<Self> {
                        Ghost::conjure()
                    }
                }
            )*
        };
    }
    non_zero_impls! {char i8 i16 i32 i64 i128 isize u8 u16 u32 u64 u128 usize}
}

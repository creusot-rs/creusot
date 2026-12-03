extern crate creusot_std;
use creusot_std::{prelude::*, std::num::NthBitLogic};

#[bitwise_proof]
pub fn test() {
    proof_assert!(0u8.nth_bit(42) == false);
    proof_assert!(42u8.nth_bit(0) == false);
    proof_assert!(42u8.nth_bit(1) == true);
}

#[bitwise_proof]
#[ensures(result == *a & 0xf_u8)]
#[ensures(result@ <= 0xf)]
pub fn bitand_ref(a: &u8) -> u8 {
    a & 0xf
}

#[bitwise_proof]
#[ensures(result == *a >> 1usize)]
pub fn shr_ref(a: &u8) -> u8 {
    a >> 1
}

#[bitwise_proof]
pub fn shr_unbounded() {
    let a = i8::MIN.unbounded_shr(8);
    proof_assert! { a == -1i8 };
    let b = 127i8.unbounded_shr(8);
    proof_assert! { b == 0i8 };
    let c = 255u8.unbounded_shr(8);
    proof_assert! { c == 0u8 };
}

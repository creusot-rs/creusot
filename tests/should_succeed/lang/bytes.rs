use creusot_std::prelude::*;

pub fn test() {
    assert! { b"A"[0] == b'A' };
    assert! { b"".len() == 0 };
    proof_assert! { b"AB"@[0] == b'A' };
    proof_assert! { b""@.len() == 0 };
}

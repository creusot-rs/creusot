#![feature(step_trait)]
extern crate creusot_std;
use creusot_std::prelude::*;
use std::iter::Step;

#[requires(s@ == seq!['Ã'])]
#[requires('Ã'.to_utf8() == seq![0xC3u8, 0x83u8])]
#[ensures(result@ == 2)]
pub fn test_string_len(s: String) -> usize {
    s.len()
}

#[requires(s@ == seq!['Ã'])]
#[requires('Ã'.to_utf8() == seq![0xC3u8, 0x83u8])]
#[ensures(result@ == 2)]
pub fn test_str_len(s: &str) -> usize {
    s.len()
}

#[requires(s@ == seq!['Ã'])]
#[requires('Ã'.to_utf8() == seq![0xC3u8, 0x83u8])]
#[ensures(result.0@ == s@ && result.1@ == Seq::empty())]
pub fn test_split_at(s: &str) -> (&str, &str) {
    let _ = <Seq<char>>::singleton_flat_map::<u8>;
    proof_assert! { s@.subsequence(0, 1) == s@ };
    s.split_at(2)
}

pub fn chars() {
    let mut r = '\u{d7ff}'..char::MAX;
    assert_eq!(r.next(), Some('\u{d7ff}'));
    assert_eq!(r.next(), Some('\u{e000}'));
    assert_eq!(Step::backward_checked('\u{e000}', 1), Some('\u{d7ff}'));
    assert_eq!((char::MAX..char::MAX).next(), None);
    assert_eq!(Step::backward_checked('\0', 1), None);
}

extern crate creusot_std;
use creusot_std::{
    logic::{Int, Seq},
    prelude::*,
};

#[logic(open)]
#[variant(seq.len())]
pub fn sum(seq: Seq<Int>) -> Int {
    pearlite! {
        if seq.is_empty() { 0 }
        else {
            seq[seq.len() - 1] + sum(seq.subsequence(0, seq.len() - 1))
        }
    }
}

#[logic(open)]
#[variant(seq.len())]
pub fn all_zero(seq: Seq<Int>) -> bool {
    pearlite! {
        if seq.is_empty() { true }
        else {
            seq[seq.len() - 1] == 0 && all_zero(seq.subsequence(0, seq.len() - 1))
        }
    }
}

#[logic(open)]
#[variant(i)]
pub fn stupid<T>(x: T, i: Int) -> bool {
    pearlite! {
        if i <= 0 {
            true
        } else if x == x {
            stupid(x, 0)
        } else {
            false
        }
    }
}

extern crate creusot_std;

use creusot_std::prelude::*;
use std::mem;

#[ensures(match result {
    Some(r) => {
        *r == (**self_)[0] && ^r == (^*self_)[0] &&
        (**self_)@.len() > 0 && (^*self_)@.len() > 0 &&
        (*^self_)@ == (**self_)@.tail() && (^^self_)@ == (^*self_)@.tail()
    }
    None => (*^self_)@.is_empty() && (^*self_)@.is_empty() && (**self_)@.is_empty() && (^^self_)@.is_empty()
})]
pub fn take_first_mut<'a, T>(self_: &mut &'a mut [T]) -> Option<&'a mut T> {
    match mem::take(self_).split_first_mut() {
        None => return None,
        Some((first, rem)) => {
            *self_ = rem;
            Some(first)
        }
    }
}

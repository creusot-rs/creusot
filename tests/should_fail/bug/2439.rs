// WHY3PROVE
use creusot_std::{invariant::Guarded, prelude::*};

#[ensures(result == 1i32)]
pub fn must_check_guarded() -> i32 {
    let mut x = 1i32;
    {
        let g = Guarded::new_m(&mut x, snapshot!(|x| x == 1i32));
        *g.inner = 0;
    }
    x
}

pub struct S<'a> {
    pub r: &'a mut bool,
}

impl<'a> Invariant for S<'a> {
    #[logic(open, prophetic)]
    fn invariant(self) -> bool {
        pearlite! { ^self.r == *self.r }
    }
}

#[ensures(false)]
pub fn must_check_invariant(s: S) {
    *s.r = !*s.r;
}

extern crate creusot_std;
use ::std::{rc::Rc, sync::Arc};
use creusot_std::prelude::*;

// The logic would believe that the ghost clone keeps the allocation alive, but the
// reference count is not incremented in the compiled program.
pub fn rc_clone(x: &Rc<i32>) {
    ghost! { let _ = x.clone(); };
}

pub fn arc_clone(x: &Arc<i32>) {
    ghost! { let _ = x.clone(); };
}

pub fn rc_new() {
    ghost! { let _ = Rc::new(1i32); };
}

pub fn arc_new() {
    ghost! { let _ = Arc::new(1i32); };
}

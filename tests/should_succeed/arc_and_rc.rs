extern crate creusot_std;

use ::std::{rc::Rc, sync::Arc};
use creusot_std::prelude::*;

pub fn rc() {
    let rc = Rc::new(1);
    proof_assert!(rc@ == 1);
    let inner = rc.as_ref();
    proof_assert!(inner@ == 1);

    let rc2 = rc.clone();
    proof_assert!(rc == rc2);

    let b = Rc::ptr_eq(&rc, &rc2);
    proof_assert!(b);

    let rc3 = Rc::new(2);
    let b2 = Rc::ptr_eq(&rc, &rc3);
    // the content of the two rc is not the same, so their pointer have to be different
    proof_assert!(!b2);
}

pub fn arc() {
    let arc = Arc::new(1);
    proof_assert!(arc@ == 1);
    let inner = arc.as_ref();
    proof_assert!(inner@ == 1);

    let arc2 = arc.clone();
    proof_assert!(arc == arc2);

    let b = Arc::ptr_eq(&arc, &arc2);
    proof_assert!(b);

    let arc3 = Arc::new(2);
    let b2 = Arc::ptr_eq(&arc, &arc3);
    // the content of the two arc is not the same, so their pointer have to be different
    proof_assert!(!b2);
}

// `ptr_eq` compares addresses, and is allowed in ghost code.
pub fn rc_ptr_eq(a: &Rc<i32>, b: &Rc<i32>) {
    let eq = ghost!(Rc::ptr_eq(a, b));
    let (pa, pb) = (Rc::as_ptr(a), Rc::as_ptr(b));
    proof_assert!(Rc::as_ptr(a) == pa);
    proof_assert!(*eq == (pa.addr_logic() == pb.addr_logic()));
}

pub fn arc_ptr_eq(a: &Arc<i32>, b: &Arc<i32>) {
    let eq = ghost!(Arc::ptr_eq(a, b));
    let (pa, pb) = (Arc::as_ptr(a), Arc::as_ptr(b));
    proof_assert!(Arc::as_ptr(a) == pa);
    proof_assert!(*eq == (pa.addr_logic() == pb.addr_logic()));
}

// Recursive types through `Rc` and `Arc`
pub struct RcList(pub Option<Rc<RcList>>);
pub struct ArcList(pub Option<Arc<ArcList>>);

pub fn rc_list(l: RcList) -> RcList {
    RcList(Some(Rc::new(l)))
}

pub fn arc_list(l: ArcList) -> ArcList {
    ArcList(Some(Arc::new(l)))
}

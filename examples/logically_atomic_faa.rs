use core::sync::atomic::Ordering;

use creusot_std::{
    ghost::FnGhost,
    prelude::*,
    std::sync::{
        atomic_sc::{AtomicI32, ordering::SeqCst},
        committer::Committer,
    },
};

type UpdateCommitter = Committer<AtomicI32, i32, SeqCst, SeqCst>;

#[requires(forall<c: &mut Committer<AtomicI32, i32, SeqCst, SeqCst>>
    !c.shot_store() ==> c.ward() == *at ==> c.val_store() == val + c.val_load() ==>
    f.precondition((c,), mode!().into_ghost()) && (f.postcondition_once((c,), (), mode!().into_ghost()) ==> (^c).shot_store())
)]
#[ensures(exists<c: &mut Committer<AtomicI32, i32, SeqCst, SeqCst>>
    !c.shot_store() && c.ward() == *at && c.val_store() == val + c.val_load() &&
    c.val_load() == result && f.postcondition_once((c,), (), mode!().into_ghost())
)]
pub fn fetch_add<F>(at: &AtomicI32, val: i32, f: Ghost<F>) -> i32
where
    // Interestingly, we do not need to have an "abort" case in the atomic update like in Iris or
    // Verus. The reason is that we do not need the permission to the atomic variable when then
    // compare_exchange operation fails.
    F: FnGhost + FnOnce(&mut Committer<AtomicI32, i32, SeqCst, SeqCst>),
{
    let mut old = at.load(Ordering::SeqCst, ghost!(|_: &_| {}));
    let old_f = snapshot!(f);
    let mut f = ghost!(Some(f.into_inner()));

    #[invariant(*f == Some(**old_f))]
    while let Err(o) = at.compare_exchange_weak(
        old,
        old.wrapping_add(val),
        Ordering::SeqCst,
        Ordering::SeqCst,
        ghost!(|c: Result<&mut UpdateCommitter, &_>| {
            if let Ok(c) = c {
                f.take().unwrap()(c)
            }
        }),
    ) {
        old = o
    }
    old
}

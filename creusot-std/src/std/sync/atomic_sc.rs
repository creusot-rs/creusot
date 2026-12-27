use crate::{
    ghost::{FnGhost, Perm, perm::PermTarget},
    prelude::*,
    std::sync::committer::Committer,
};
use core::sync::atomic::Ordering;

pub mod ordering {
    pub struct SeqCst;
}
use ordering::SeqCst;

macro_rules! impl_atomic {
    ($( ($type:ty, $atomic_type:ident $(< $T:ident >)?) ),+) => { $(

        /// Creusot wrapper around [`std::sync::atomic::$atomic_type`]
        #[doc = concat!("Creusot wrapper around [`std::sync::atomic::", stringify!($atomic_type), "`].")]
        pub struct $atomic_type $(< $T >)?(::core::sync::atomic::$atomic_type $(< $T >)?);

        impl $(< $T >)? PermTarget for $atomic_type $(< $T >)? {
            type Value = $type;
            type Objectiveness = ();
        }

        impl $(< $T >)? $atomic_type $(< $T >)? {
            #[ensures(result.1.val() == val)]
            #[ensures(*result.1.ward() == result.0)]
            #[inline(always)]
            #[trusted]
            #[check(terminates)]
            #[erasure(core::sync::atomic::$atomic_type$(::<$T>)?::new)]
            pub fn new(val: $type) -> (Self, Ghost<Perm<$atomic_type $(< $T >)?>>) {
                (Self(::core::sync::atomic::$atomic_type::new(val)), Ghost::conjure())
            }

            #[doc = concat!("Wrapper for [`std::sync::atomic::", stringify!($atomic_type), "::into_inner`].")]
            #[requires(self == *own.ward())]
            #[ensures(result == own.val())]
            #[inline(always)]
            #[trusted]
            #[erasure(core::sync::atomic::$atomic_type$(::<$T>)?::into_inner)]
            pub fn into_inner(self, own: Ghost<Perm<$atomic_type $(< $T >)?>>) -> $type {
                self.0.into_inner()
            }

            #[doc = concat!("Wrapper for [`std::sync::atomic::", stringify!($atomic_type), "::compare_exchange`].")]
            #[doc = ""]
            #[doc = "The load and the store are always sequentially consistent."]
            #[requires(success == Ordering::SeqCst && failure == Ordering::SeqCst)]
            #[requires(forall<c: &mut Committer<Self, $type, SeqCst, SeqCst>>
                !c.shot_store() ==> c.ward() == *self ==>
                c.val_load().deep_model() == current.deep_model() ==>
                c.val_store() == new ==>
                f.precondition((Ok(c),)) && (f.postcondition_once((Ok(c),), ()) ==> (^c).shot_store())
            )]
            #[requires(forall<c: &Committer<Self, $type, SeqCst, ()>>
                !c.shot_store() ==> c.ward() == *self ==>
                // NOTE: This following line is not present for `weak`
                c.val_load().deep_model() != current.deep_model() ==>
                f.precondition((Err(c),))
            )]
            #[ensures(
                (exists<c: &mut Committer<Self, $type, SeqCst, SeqCst>>
                    !c.shot_store() && c.ward() == *self &&
                    c.val_load().deep_model() == current.deep_model() &&
                    c.val_store() == new &&
                    result == Ok(c.val_load()) &&
                    f.postcondition_once((Ok(c),), ())) ||
                (exists<c: &Committer<Self, $type, SeqCst, ()>>
                    !c.shot_store() && c.ward() == *self &&
                    // NOTE: This following line is not present for `weak`
                    c.val_load().deep_model() != current.deep_model() &&
                    result == Err(c.val_load()) &&
                    f.postcondition_once((Err(c),), ()))
            )]
            #[inline(always)]
            #[trusted]
            #[erasure(core::sync::atomic::$atomic_type$(::<$T>)?::compare_exchange)]
            pub fn compare_exchange<F>(&self, current: $type, new: $type, success: Ordering, failure: Ordering, f: Ghost<F>) -> Result<$type, $type>
            where
                F: FnGhost + FnOnce(Result<
                    &mut Committer<Self, $type, SeqCst, SeqCst>,
                    &Committer<Self, $type, SeqCst, ()>
                >,
            )
            {
                self.0.compare_exchange(current, new, success, failure)
            }

            #[doc = concat!("Wrapper for [`std::sync::atomic::", stringify!($atomic_type), "::compare_exchange_weak`].")]
            #[doc = ""]
            #[doc = "The load and the store are always sequentially consistent."]
            #[requires(success == Ordering::SeqCst && failure == Ordering::SeqCst)]
            #[requires(forall<c: &mut Committer<Self, $type, SeqCst, SeqCst>>
                !c.shot_store() ==> c.ward() == *self ==>
                c.val_load().deep_model() == current.deep_model() ==>
                c.val_store() == new ==>
                f.precondition((Ok(c),)) && (f.postcondition_once((Ok(c),), ()) ==> (^c).shot_store())
            )]
            #[requires(forall<c: &Committer<Self, $type, SeqCst, ()>>
                !c.shot_store() ==> c.ward() == *self ==>
                f.precondition((Err(c),))
            )]
            #[ensures(
                (exists<c: &mut Committer<Self, $type, SeqCst, SeqCst>>
                    !c.shot_store() && c.ward() == *self &&
                    c.val_load().deep_model() == current.deep_model() &&
                    c.val_store() == new &&
                    result == Ok(c.val_load()) &&
                    f.postcondition_once((Ok(c),), ())) ||
                (exists<c: &Committer<Self, $type, SeqCst, ()>>
                    !c.shot_store() && c.ward() == *self &&
                    result == Err(c.val_load()) &&
                    f.postcondition_once((Err(c),), ()))
            )]
            #[inline(always)]
            #[trusted]
            #[erasure(core::sync::atomic::$atomic_type$(::<$T>)?::compare_exchange_weak)]
            pub fn compare_exchange_weak<F>(&self, current: $type, new: $type, success: Ordering, failure: Ordering, f: Ghost<F>) -> Result<$type, $type>
            where
                F: FnGhost + FnOnce(Result<
                    &mut Committer<Self, $type, SeqCst, SeqCst>,
                    &Committer<Self, $type, SeqCst, ()>
                >,
            )
            {
                self.0.compare_exchange_weak(current, new, success, failure)
            }

            #[doc = concat!("Wrapper for [`std::sync::atomic::", stringify!($atomic_type), "::load`].")]
            #[doc = ""]
            #[doc = "The load is always sequentially consistent."]
            #[requires(order == Ordering::SeqCst)]
            #[requires(forall<c: &Committer<Self, $type, SeqCst, ()>>
                !c.shot_store() ==> c.ward() == *self ==> f.precondition((c,))
            )]
            #[ensures(exists<c: &Committer<Self, $type, SeqCst, ()>>
                !c.shot_store() && c.ward() == *self && c.val_load() == result && f.postcondition_once((c,), ())
            )]
            #[inline(always)]
            #[trusted]
            #[erasure(core::sync::atomic::$atomic_type$(::< $T >)?::load)]
            pub fn load<F>(&self, order: Ordering, f: Ghost<F>) -> $type
            where
                F: FnGhost + FnOnce(&Committer<Self, $type, SeqCst, ()>),
            {
                self.0.load(order)
            }

            #[doc = concat!("Wrapper for [`std::sync::atomic::", stringify!($atomic_type), "::store`].")]
            #[doc = ""]
            #[doc = "The store is always sequentially consistent."]
            #[requires(order == Ordering::SeqCst)]
            #[requires(forall<c: &mut Committer<Self, $type, (), SeqCst>>
                !c.shot_store() ==> c.ward() == *self ==> c.val_store() == val ==>
                f.precondition((c,)) && (f.postcondition_once((c,), ()) ==> (^c).shot_store())
            )]
            #[ensures(exists<c: &mut Committer<Self, $type, (), SeqCst>>
                !c.shot_store() && c.ward() == *self && c.val_store() == val &&
                f.postcondition_once((c,), ())
            )]
            #[inline(always)]
            #[trusted]
            #[erasure(core::sync::atomic::$atomic_type$(::< $T >)?::store)]
            pub fn store<F>(&self, val: $type, order: Ordering, f: Ghost<F>)
            where
                F: FnGhost + FnOnce(&mut Committer<Self, $type, (), SeqCst>),
            {
                self.0.store(val, order)
            }

            #[doc = concat!("Wrapper for [`std::sync::atomic::", stringify!($atomic_type), "::try_update`].")]
            #[doc = ""]
            #[doc = "All operations are always sequentially consistent"]
            #[requires(forall<x, f2> f.hist_inv(f2) ==> f2.precondition(x))]
            #[requires(forall<current: $type, new: $type, c: &mut Committer<Self, $type, SeqCst, SeqCst>, f2, f3>
                !c.shot_store() ==> c.ward() == *self ==>
                f.hist_inv(f2) ==>
                f2.postcondition_mut((current,), f3, Some(new)) ==>
                c.val_load().deep_model() == current.deep_model() ==>
                c.val_store() == new ==>
                g.precondition((c,)) && (g.postcondition_once((c,), ()) ==> (^c).shot_store())
            )]
            #[ensures(match result {
                Ok(res) => exists<current: $type, new, f2, f3>
                    current.deep_model() == res.deep_model() &&
                    f.hist_inv(f2) && f2.postcondition_mut((current,), f3, Some(new)) &&
                    resolve(f3) &&
                    exists<c: &mut Committer<Self, $type, SeqCst, SeqCst>>
                        !c.shot_store() && c.ward() == *self &&
                        c.val_load().deep_model() == res.deep_model() &&
                        c.val_store() == new &&
                        g.postcondition_once((c,), ()),
                Err(current) => exists<f2, f3> f.hist_inv(f2) && f2.postcondition_mut((current,), f3, None) &&
                    resolve(f3) && resolve(g),
            })]
            pub fn try_update<F, G>(&self, mut f: F, g: Ghost<G>) -> Result<$type, $type>
            where
                F: FnMut($type) -> Option<$type>,
                G: FnGhost + FnOnce(&mut Committer<Self, $type, SeqCst, SeqCst>),
            {
                let mut prev = self.load(Ordering::SeqCst, ghost!(|_: &_| {}));
                let _f_snap = snapshot!(f);
                let _g_snap = snapshot!(*g);
                let mut g = ghost!(Some(g.into_inner()));
                #[invariant(*g == Some(*_g_snap))]
                #[invariant(_f_snap.hist_inv(f))]
                while let Some(next) = f(prev) {
                    match self.compare_exchange_weak(
                        prev,
                        next,
                        Ordering::SeqCst,
                        Ordering::SeqCst,
                        ghost!(|c: Result<&mut _, &_>| match c {
                            Ok(c) => {
                                (g.take().unwrap())(c)
                            }
                            Err(_) => {}
                        }),
                    ) {
                        x @ Ok(_) => return x,
                        Err(next_prev) => prev = next_prev,
                    }
                }
                Err(prev)
            }

        }

    )* };
}

macro_rules! impl_atomic_int {
    ($( ($int_type:ty, $atomic_type:ident) ),+) => { $(

        impl_atomic!(($int_type, $atomic_type));

        impl $atomic_type {
            #[doc = concat!("Wrapper for [`std::sync::atomic::", stringify!($atomic_type), "::fetch_add`].")]
            #[doc = ""]
            #[doc = "The ordering is always sequentially consistent."]
            #[requires(order == Ordering::SeqCst)]
            #[requires(forall<c: &mut Committer<Self, $int_type, SeqCst, SeqCst>>
                !c.shot_store() ==> c.ward() == *self ==> c.val_store() == val + c.val_load() ==>
                f.precondition((c,)) && (f.postcondition_once((c,), ()) ==> (^c).shot_store())
            )]
            #[ensures(exists<c: &mut Committer<Self, $int_type, SeqCst, SeqCst>>
                !c.shot_store() && c.ward() == *self && c.val_store() == val + c.val_load() &&
                c.val_load() == result && f.postcondition_once((c,), ())
            )]
            #[inline(always)]
            #[trusted]
            #[erasure(core::sync::atomic::$atomic_type::fetch_add)]
            pub fn fetch_add<F>(&self, val: $int_type, order: Ordering, f: Ghost<F>) -> $int_type
            where
                F: FnGhost + FnOnce(&mut Committer<Self, $int_type, SeqCst, SeqCst>),
            {
                self.0.fetch_add(val, order)
            }

            #[doc = concat!("Wrapper for [`std::sync::atomic::", stringify!($atomic_type), "::fetch_sub`].")]
            #[doc = ""]
            #[doc = "The ordering is always sequentially consistent."]
            #[requires(order == Ordering::SeqCst)]
            #[requires(forall<c: &mut Committer<Self, $int_type, SeqCst, SeqCst>>
                !c.shot_store() ==> c.ward() == *self ==> c.val_store() == c.val_load() - val ==>
                f.precondition((c,)) && (f.postcondition_once((c,), ()) ==> (^c).shot_store())
            )]
            #[ensures(exists<c: &mut Committer<Self, $int_type, SeqCst, SeqCst>>
                !c.shot_store() && c.ward() == *self && c.val_store() == c.val_load() - val &&
                c.val_load() == result && f.postcondition_once((c,), ())
            )]
            #[inline(always)]
            #[trusted]
            #[erasure(core::sync::atomic::$atomic_type::fetch_sub)]
            pub fn fetch_sub<F>(&self, val: $int_type, order: Ordering, f: Ghost<F>) -> $int_type
            where
                F: FnGhost + FnOnce(&mut Committer<Self, $int_type, SeqCst, SeqCst>),
            {
                self.0.fetch_sub(val, order)
            }

            #[doc = concat!("Wrapper for [`std::sync::atomic::", stringify!($atomic_type), "::fetch_max`].")]
            #[doc = ""]
            #[doc = "The ordering is always sequentially consistent."]
            #[requires(order == Ordering::SeqCst)]
            #[requires(forall<c: &mut Committer<Self, $int_type, SeqCst, SeqCst>>
                !c.shot_store() ==> c.ward() == *self ==> c.val_store()@ == val@.max(c.val_load()@) ==>
                f.precondition((c,)) && (f.postcondition_once((c,), ()) ==> (^c).shot_store())
            )]
            #[ensures(exists<c: &mut Committer<Self, $int_type, SeqCst, SeqCst>>
                !c.shot_store() && c.ward() == *self && c.val_store()@ == val@.max(c.val_load()@) &&
                c.val_load() == result && f.postcondition_once((c,), ())
            )]
            #[inline(always)]
            #[trusted]
            #[erasure(core::sync::atomic::$atomic_type::fetch_max)]
            pub fn fetch_max<F>(&self, val: $int_type, order: Ordering, f: Ghost<F>) -> $int_type
            where
                F: FnGhost + FnOnce(&mut Committer<Self, $int_type, SeqCst, SeqCst>),
            {
                self.0.fetch_max(val, order)
            }

            #[doc = concat!("Wrapper for [`std::sync::atomic::", stringify!($atomic_type), "::fetch_min`].")]
            #[doc = ""]
            #[doc = "The ordering is always sequentially consistent."]
            #[requires(order == Ordering::SeqCst)]
            #[requires(forall<c: &mut Committer<Self, $int_type, SeqCst, SeqCst>>
                !c.shot_store() ==> c.ward() == *self ==> c.val_store()@ == val@.min(c.val_load()@) ==>
                f.precondition((c,)) && (f.postcondition_once((c,), ()) ==> (^c).shot_store())
            )]
            #[ensures(exists<c: &mut Committer<Self, $int_type, SeqCst, SeqCst>>
                !c.shot_store() && c.ward() == *self && c.val_store()@ == val@.min(c.val_load()@) &&
                c.val_load() == result && f.postcondition_once((c,), ())
            )]
            #[inline(always)]
            #[trusted]
            #[erasure(core::sync::atomic::$atomic_type::fetch_min)]
            pub fn fetch_min<F>(&self, val: $int_type, order: Ordering, f: Ghost<F>) -> $int_type
            where
                F: FnGhost + FnOnce(&mut Committer<Self, $int_type, SeqCst, SeqCst>),
            {
                self.0.fetch_min(val, order)
            }
        }

    )* };
}

impl_atomic! {
    (bool, AtomicBool),
    (*mut T, AtomicPtr<T>)
}

impl_atomic_int! {
    (i8, AtomicI8),
    (u8, AtomicU8),
    (i16, AtomicI16),
    (u16, AtomicU16),
    (i32, AtomicI32),
    (u32, AtomicU32),
    (i64, AtomicI64),
    (u64, AtomicU64),
    (isize, AtomicIsize),
    (usize, AtomicUsize)
}

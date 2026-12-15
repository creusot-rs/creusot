use crate::{
    ghost::{FnGhost, Perm, perm::PermTarget},
    logic::FMap,
    prelude::*,
    std::sync::{
        committer::Committer,
        view::{AcquireSyncView, HasTimestamp, ReleaseSyncView, SyncView, Timestamp},
    },
};
use core::sync::atomic::{Ordering, fence};

/// Creusot type-level wrappers around [`std::sync::atomic::Ordering`].
pub mod ordering {
    use core::sync::atomic::Ordering;

    pub trait OrderingTy {
        const ORDERING: Ordering;
    }

    pub trait LoadOrdering: OrderingTy {}
    pub trait StoreOrdering: OrderingTy {}
    pub trait UpdateOrdering: OrderingTy {
        type Load: LoadOrdering;
        type Store: StoreOrdering;
    }

    macro_rules! impl_ordering {
        ( $order:ident, load = $load:ident, store = $store:ident ) => {
            pub struct $order;

            impl OrderingTy for $order {
                const ORDERING: Ordering = Ordering::$order;
            }

            impl UpdateOrdering for $order {
                type Load = $load;
                type Store = $store;
            }
        };
    }

    impl_ordering!(Relaxed, load = Relaxed, store = Relaxed);
    impl_ordering!(Acquire, load = Acquire, store = Relaxed);
    impl_ordering!(Release, load = Relaxed, store = Release);
    impl_ordering!(AcqRel, load = Acquire, store = Release);

    impl LoadOrdering for Relaxed {}
    impl StoreOrdering for Relaxed {}
    impl LoadOrdering for Acquire {}
    impl StoreOrdering for Release {}
}

use ordering::{LoadOrdering, StoreOrdering, UpdateOrdering};

macro_rules! impl_atomic {
    ($( ($type:ty, $atomic_type:ident $(< $T:ident >)?) ),+) => { $(

        #[doc = concat!("Creusot wrapper around [`std::sync::atomic::", stringify!($atomic_type), "`].")]
        pub struct $atomic_type $(< $T >)?(::core::sync::atomic::$atomic_type $(< $T >)?);

        impl $(< $T >)? PermTarget for $atomic_type $(< $T >)? {
            type Value = FMap<Timestamp, ($type, SyncView)>;
            type Objectiveness = ();
        }

        impl $(< $T >)? HasTimestamp for $atomic_type $(< $T >)? {
            #[logic(opaque)]
            fn get_timestamp(self, _: SyncView) -> Timestamp {
                dead
            }

            #[logic(law)]
            #[trusted]
            fn get_timestamp_monotonic(self, x: SyncView, y: SyncView) {}
        }

        impl $(< $T >)? $atomic_type $(< $T >)? {
            #[ensures(result.1.val() == FMap::singleton(result.0.get_timestamp(^sync_view), (val, ^sync_view)))]
            #[ensures(**sync_view <= ^sync_view)]
            #[ensures(*result.1.ward() == result.0)]
            #[inline(always)]
            #[trusted]
            #[check(terminates)]
            #[erasure(core::sync::atomic::$atomic_type$(::<$T>)?::new)]
            pub fn new(val: $type, sync_view: Ghost<&mut SyncView>) -> (Self, Ghost<Perm<$atomic_type $(< $T >)?>>) {
                (Self(core::sync::atomic::$atomic_type::new(val)), Ghost::conjure())
            }

            #[doc = concat!("Wrapper for [`std::sync::atomic::", stringify!($atomic_type), "::into_inner`].")]
            #[requires(self == *own.ward())]
            #[ensures(match own.val().lookup(self.get_timestamp(*result.1)) { Some((v, _)) => result.0 == v, None => false })]
            #[ensures(forall<t> match own.val().lookup(t) {
                Some((_, view)) => t <= self.get_timestamp(*result.1) && view <= *result.1,
                None => true
            })]
            #[inline(always)]
            #[trusted]
            #[check(terminates)]
            #[erasure(core::sync::atomic::$atomic_type$(::<$T>)?::into_inner)]
            pub fn into_inner(self, own: Ghost<Perm<$atomic_type $(< $T >)?>>) -> ($type, Ghost<SyncView>) {
                (self.0.into_inner(), Ghost::conjure())
            }


            #[doc = "Clear the old unusable history, thanks to the full ownership of the atomic."]
            #[requires(*self == *own.ward())]
            #[ensures(**sync_view <= ^sync_view)]
            #[ensures(match (*own).val().lookup(self.get_timestamp(^sync_view)) {
                Some((v, _)) => (^own).val() == FMap::singleton(self.get_timestamp(^sync_view), (v, **sync_view)),
                None => false
            })]
            #[ensures(forall<t> match own.val().lookup(t) {
                Some((_, view)) => t <= self.get_timestamp(^sync_view) && view <= ^sync_view,
                None => true
            })]
            #[ensures(*self == ^self)]
            #[inline(always)]
            #[trusted]
            #[check(terminates)]
            pub fn refresh(&mut self, own: Ghost<&mut Perm<$atomic_type $(< $T >)?>>, sync_view: Ghost<&mut SyncView>) {}

            #[doc = concat!("Wrapper for [`std::sync::atomic::", stringify!($atomic_type), "::compare_exchange`].")]
            #[doc = ""]
            #[doc = "The load and the store are always sequentially consistent."]
            #[requires(success == Success::ORDERING && failure == Failure::ORDERING)]
            #[requires(forall<c: &mut Committer<Self, $type, _, _>>
                !c.shot_store() ==> c.ward() == *self ==>
                c.val_load().deep_model() == current.deep_model() ==>
                c.val_store() == new ==>
                f.precondition((Ok(c),)) && (f.postcondition_once((Ok(c),), ()) ==> (^c).shot_store())
            )]
            #[requires(forall<c: &Committer<Self, $type, _, _>>
                !c.shot_store() ==> c.ward() == *self ==>
                // NOTE: This following line is not present for `weak`
                c.val_load().deep_model() != current.deep_model() ==>
                f.precondition((Err(c),))
            )]
            #[ensures(
                (exists<c: &mut Committer<Self, $type, _, _>>
                    !c.shot_store() && c.ward() == *self &&
                    c.val_load().deep_model() == current.deep_model() &&
                    c.val_store() == new &&
                    result == Ok(c.val_load()) &&
                    f.postcondition_once((Ok(c),), ())) ||
                (exists<c: &Committer<Self, $type, _, _>>
                    !c.shot_store() && c.ward() == *self &&
                    // NOTE: This following line is not present for `weak`
                    c.val_load().deep_model() != current.deep_model() &&
                    result == Err(c.val_load()) &&
                    f.postcondition_once((Err(c),), ())
                )
            )]
            #[inline(always)]
            #[trusted]
            #[erasure(core::sync::atomic::$atomic_type$(::<$T>)?::compare_exchange)]
            pub fn compare_exchange<F, Success: UpdateOrdering, Failure: LoadOrdering>(&self, current: $type, new: $type, success: Ordering, failure: Ordering, f: Ghost<F>) -> Result<$type, $type>
            where
                F: FnGhost + FnOnce(Result<
                    &mut Committer<Self, $type, Success::Load, Success::Store>,
                    &Committer<Self, $type, Failure, ()>
                >,
            )
            {
                self.0.compare_exchange(
                    current,
                    new,
                    if cfg!(feature = "sc-drf") { Ordering::SeqCst } else { success },
                    if cfg!(feature = "sc-drf") { Ordering::SeqCst } else { failure }
                )
            }

            #[doc = concat!("Wrapper for [`std::sync::atomic::", stringify!($atomic_type), "::compare_exchange_weak`].")]
            #[doc = ""]
            #[doc = "The load and the store are always sequentially consistent."]
            #[requires(success == Success::ORDERING && failure == Failure::ORDERING)]
            #[requires(forall<c: &mut Committer<Self, $type, _, _>>
                !c.shot_store() ==> c.ward() == *self ==>
                c.val_load().deep_model() == current.deep_model() ==>
                c.val_store() == new ==>
                f.precondition((Ok(c),)) && (f.postcondition_once((Ok(c),), ()) ==> (^c).shot_store())
            )]
            #[requires(forall<c: &Committer<Self, $type, _, _>>
                !c.shot_store() ==> c.ward() == *self ==>
                f.precondition((Err(c),))
            )]
            #[ensures(
                (exists<c: &mut Committer<Self, $type, _, _>>
                    !c.shot_store() && c.ward() == *self &&
                    c.val_load().deep_model() == current.deep_model() &&
                    c.val_store() == new &&
                    result == Ok(c.val_load()) &&
                    f.postcondition_once((Ok(c),), ())) ||
                (exists<c: &Committer<Self, $type, _, _>>
                    !c.shot_store() && c.ward() == *self &&
                    result == Err(c.val_load()) &&
                    f.postcondition_once((Err(c),), ())
                )
            )]
            #[inline(always)]
            #[trusted]
            #[erasure(core::sync::atomic::$atomic_type$(::<$T>)?::compare_exchange_weak)]
            pub fn compare_exchange_weak<F, Success: UpdateOrdering, Failure: LoadOrdering>(&self, current: $type, new: $type, success: Ordering, failure: Ordering, f: Ghost<F>) -> Result<$type, $type>
            where
                F: FnGhost + FnOnce(Result<
                    &mut Committer<Self, $type, Success::Load, Success::Store>,
                    &Committer<Self, $type, Failure, ()>
                >,
            )
            {
                self.0.compare_exchange_weak(
                    current,
                    new,
                    if cfg!(feature = "sc-drf") { Ordering::SeqCst } else { success },
                    if cfg!(feature = "sc-drf") { Ordering::SeqCst } else { failure }
                )
            }

            #[doc = concat!("Wrapper for [`std::sync::atomic::", stringify!($atomic_type), "::load`].")]
            #[requires(order == Load::ORDERING)]
            #[requires(forall<c: &Committer<Self, $type, Load, ()>>
                !c.shot_store() ==> c.ward() == *self ==> f.precondition((c,))
            )]
            #[ensures(exists<c: &Committer<Self, $type, Load, ()>>
                !c.shot_store() && c.ward() == *self && c.val_load() == result && f.postcondition_once((c,), ())
            )]
            #[inline(always)]
            #[trusted]
            #[erasure(core::sync::atomic::$atomic_type$(::< $T >)?::load)]
            pub fn load<F, Load: LoadOrdering>(&self, order: Ordering, f: Ghost<F>) -> $type
            where
                F: FnGhost + FnOnce(&Committer<Self, $type, Load, ()>),
            {
                self.0.load(if cfg!(feature = "sc-drf") { Ordering::SeqCst } else { order })
            }

            #[doc = concat!("Wrapper for [`std::sync::atomic::", stringify!($atomic_type), "::store`].")]
            #[requires(order == Store::ORDERING)]
            #[requires(forall<c: &mut Committer<Self, $type, (), Store>>
                !c.shot_store() ==> c.ward() == *self ==> c.val_store() == val ==>
                f.precondition((c,)) && (f.postcondition_once((c,), ()) ==> (^c).shot_store())
            )]
            #[ensures(exists<c: &mut Committer<Self, $type, (), Store>>
                !c.shot_store() && c.ward() == *self && c.val_store() == val &&
                f.postcondition_once((c,), ())
            )]
            #[inline(always)]
            #[trusted]
            #[erasure(core::sync::atomic::$atomic_type$(::< $T >)?::store)]
            pub fn store<F, Store: StoreOrdering>(&self, val: $type, order: Ordering, f: Ghost<F>)
            where
                F: FnGhost + FnOnce(&mut Committer<Self, $type, (), Store>),
            {
                self.0.store(
                    val,
                    if cfg!(feature = "sc-drf") { Ordering::SeqCst } else { order },
                )
            }
        }

    )* };
}

macro_rules! impl_atomic_int {
    ($( ($int_type:ty, $atomic_type:ident) ),+) => { $(

        impl_atomic!(($int_type, $atomic_type));

        impl $atomic_type {
            #[doc = concat!("Wrapper for [`std::sync::atomic::", stringify!($atomic_type), "::fetch_add`].")]
            #[requires(order == Ord::ORDERING)]
            #[requires(forall<c: &mut Committer<Self, $int_type, Ord::Load, Ord::Store>>
                !c.shot_store() ==> c.ward() == *self ==> c.val_store() == val + c.val_load() ==>
                f.precondition((c,)) && (f.postcondition_once((c,), ()) ==> (^c).shot_store())
            )]
            #[ensures(exists<c: &mut Committer<Self, $int_type, Ord::Load, Ord::Store>>
                !c.shot_store() && c.ward() == *self && c.val_store() == val + c.val_load() &&
                c.val_load() == result && f.postcondition_once((c,), ())
            )]
            #[inline(always)]
            #[trusted]
            #[erasure(core::sync::atomic::$atomic_type::fetch_add)]
            pub fn fetch_add<F, Ord: UpdateOrdering>(&self, val: $int_type, order: Ordering, f: Ghost<F>) -> $int_type
            where
                F: FnGhost + FnOnce(&mut Committer<Self, $int_type, Ord::Load, Ord::Store>),
            {
                self.0.fetch_add(
                    val,
                    if cfg!(feature = "sc-drf") { Ordering::SeqCst } else { order },
                )
            }

            #[doc = concat!("Wrapper for [`std::sync::atomic::", stringify!($atomic_type), "::fetch_sub`].")]
            #[requires(order == Ord::ORDERING)]
            #[requires(forall<c: &mut Committer<Self, $int_type, Ord::Load, Ord::Store>>
                !c.shot_store() ==> c.ward() == *self ==> c.val_store() == val - c.val_load() ==>
                f.precondition((c,)) && (f.postcondition_once((c,), ()) ==> (^c).shot_store())
            )]
            #[ensures(exists<c: &mut Committer<Self, $int_type, Ord::Load, Ord::Store>>
                !c.shot_store() && c.ward() == *self && c.val_store() == val - c.val_load() &&
                c.val_load() == result && f.postcondition_once((c,), ())
            )]
            #[inline(always)]
            #[trusted]
            #[erasure(core::sync::atomic::$atomic_type::fetch_sub)]
            pub fn fetch_sub<F, Ord: UpdateOrdering>(&self, val: $int_type, order: Ordering, f: Ghost<F>) -> $int_type
            where
                F: FnGhost + FnOnce(&mut Committer<Self, $int_type, Ord::Load, Ord::Store>),
            {
                self.0.fetch_sub(
                    val,
                    if cfg!(feature = "sc-drf") { Ordering::SeqCst } else { order },
                )
            }

            #[doc = concat!("Wrapper for [`std::sync::atomic::", stringify!($atomic_type), "::fetch_max`].")]
            #[requires(order == Ord::ORDERING)]
            #[requires(forall<c: &mut Committer<Self, $int_type, Ord::Load, Ord::Store>>
                !c.shot_store() ==> c.ward() == *self ==> c.val_store()@ == val@.max(c.val_load()@) ==>
                f.precondition((c,)) && (f.postcondition_once((c,), ()) ==> (^c).shot_store())
            )]
            #[ensures(exists<c: &mut Committer<Self, $int_type, Ord::Load, Ord::Store>>
                !c.shot_store() && c.ward() == *self && c.val_store()@ == val@.max(c.val_load()@) &&
                c.val_load() == result && f.postcondition_once((c,), ())
            )]
            #[inline(always)]
            #[trusted]
            #[erasure(core::sync::atomic::$atomic_type::fetch_max)]
            pub fn fetch_max<F, Ord: UpdateOrdering>(&self, val: $int_type, order: Ordering, f: Ghost<F>) -> $int_type
            where
                F: FnGhost + FnOnce(&mut Committer<Self, $int_type, Ord::Load, Ord::Store>),
            {
                self.0.fetch_max(
                    val,
                    if cfg!(feature = "sc-drf") { Ordering::SeqCst } else { order },
                )
            }

            #[doc = concat!("Wrapper for [`std::sync::atomic::", stringify!($atomic_type), "::fetch_min`].")]
            #[requires(order == Ord::ORDERING)]
            #[requires(forall<c: &mut Committer<Self, $int_type, Ord::Load, Ord::Store>>
                !c.shot_store() ==> c.ward() == *self ==> c.val_store()@ == val@.min(c.val_load()@) ==>
                f.precondition((c,)) && (f.postcondition_once((c,), ()) ==> (^c).shot_store())
            )]
            #[ensures(exists<c: &mut Committer<Self, $int_type, Ord::Load, Ord::Store>>
                !c.shot_store() && c.ward() == *self && c.val_store()@ == val@.min(c.val_load()@) &&
                c.val_load() == result && f.postcondition_once((c,), ())
            )]
            #[inline(always)]
            #[trusted]
            #[erasure(core::sync::atomic::$atomic_type::fetch_min)]
            pub fn fetch_min<F, Ord: UpdateOrdering>(&self, val: $int_type, order: Ordering, f: Ghost<F>) -> $int_type
            where
                F: FnGhost + FnOnce(&mut Committer<Self, $int_type, Ord::Load, Ord::Store>),
            {
                self.0.fetch_min(
                    val,
                    if cfg!(feature = "sc-drf") { Ordering::SeqCst } else { order },
                )
            }
        }

    )* };
}

#[cfg(target_has_atomic = "8")]
impl_atomic!((bool, AtomicBool));
#[cfg(target_has_atomic = "ptr")]
impl_atomic!((*mut T, AtomicPtr<T>));

#[cfg(target_has_atomic = "8")]
impl_atomic_int!((i8, AtomicI8), (u8, AtomicU8));
#[cfg(target_has_atomic = "16")]
impl_atomic_int!((i16, AtomicI16), (u16, AtomicU16));
#[cfg(target_has_atomic = "32")]
impl_atomic_int!((i32, AtomicI32), (u32, AtomicU32));
#[cfg(target_has_atomic = "64")]
impl_atomic_int!((i64, AtomicI64), (u64, AtomicU64));

// FIXME: somehow, AtomicI128 is feature-gated, but I cannot eanble the feature?
//#[cfg(target_has_atomic = "128")]
//impl_atomic_int!((i128, AtomicI128), (u128, AtomicU128));

#[cfg(target_has_atomic = "ptr")]
impl_atomic_int!((isize, AtomicIsize), (usize, AtomicUsize));

#[requires(ordering == Ordering::Release)]
#[ensures(*sync_view == result@)]
#[trusted]
#[erasure(core::sync::atomic::fence)]
pub fn fence_release(ordering: Ordering, sync_view: Ghost<SyncView>) -> Ghost<ReleaseSyncView> {
    fence(Ordering::Release);
    Ghost::conjure()
}

#[requires(ordering == Ordering::Acquire)]
#[ensures(acq_view@ == *result)]
#[trusted]
#[erasure(core::sync::atomic::fence)]
pub fn fence_acquire(ordering: Ordering, acq_view: Ghost<AcquireSyncView>) -> Ghost<SyncView> {
    fence(Ordering::Acquire);
    Ghost::conjure()
}

#[requires(ordering == Ordering::AcqRel)]
#[ensures(acq_view@ == result@)]
#[trusted]
#[erasure(core::sync::atomic::fence)]
pub fn fence_acqrel(
    ordering: Ordering,
    acq_view: Ghost<AcquireSyncView>,
) -> Ghost<ReleaseSyncView> {
    fence(Ordering::AcqRel);
    Ghost::conjure()
}

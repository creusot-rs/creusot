use crate::prelude::*;

#[cfg(creusot)]
pub use creusot_std_proc::Hash;

#[cfg(not(creusot))]
pub use core::hash::Hash;

pub trait HashSpec: DeepModel {
    #[ensures(forall<x: Self> x.deep_model() == self.deep_model() ==> x.hash_log(h) == result)]
    #[logic]
    fn hash_log<H: HasherLogic>(self, h: H) -> H;

    #[ensures(forall<x: Seq<Self>> x.deep_model() == data.deep_model() ==> x.hash_slice(h) == result)]
    #[variant(data)]
    #[logic]
    fn hash_slice<H: HasherLogic>(data: Seq<Self>, h: H) -> H {
        if data.len() == 0 {
            h
        } else {
            hash_slice(data.subsequence(1, data.len()), data[0].hash_log(h))
        }
    }
}

pub trait HasherSpec {
    type HashingState: HasherLogic;

    #[logic]
    fn hashing_state(self) -> Self::HashingState;
}

pub trait HasherLogic: Sized {
    #[logic]
    fn write(self, x: Seq<u8>) -> Self;

    #[logic]
    fn write_u8(self, x: u8) -> Self;

    #[logic]
    fn write_u16(self, x: u16) -> Self;

    #[logic]
    fn write_u32(self, x: u32) -> Self;

    #[logic]
    fn write_u64(self, x: u64) -> Self;

    #[logic]
    fn write_u128(self, x: u128) -> Self;

    #[logic]
    fn write_usize(self, x: usize) -> Self;

    #[logic]
    fn write_i8(self, x: i8) -> Self;

    #[logic]
    fn write_i16(self, x: i16) -> Self;

    #[logic]
    fn write_i32(self, x: i32) -> Self;

    #[logic]
    fn write_i64(self, x: i64) -> Self;

    #[logic]
    fn write_i128(self, x: i128) -> Self;

    #[logic]
    fn write_isize(self, x: isize) -> Self;

    #[logic]
    fn write_str(self, x: Seq<char>) -> Self;

    #[cfg(feature = "nightly")]
    #[logic]
    fn write_length_prefix(self, x: usize) -> Self;

    #[logic]
    fn finish(self) -> u64;
}

pub trait BuildHasherSpec: core::hash::BuildHasher
where
    Self::Hasher: HasherSpec,
{
    #[logic]
    fn hashing_state(self) -> <Self::Hasher as HasherSpec>::HashingState;
}

extern_spec! {
    mod core {
        mod hash {
            trait core::hash::Hash: HashSpec {
                #[ensures((^hasher).hashing_state() == self.hash_log((*hasher).hashing_state()))]
                fn hash<H: core::hash::Hasher + HasherSpec>(&self, hasher: &mut H);

                #[ensures((^hasher).hashing_state() == HasherSpec::hash_slice(data@, (*hasher).hashing_state()))]
                fn hash_slice<H: core::hash::Hasher + HasherSpec>(data: &[Self], hasher: &mut H) where Self: Sized {
                    #[variant(data@.len() - produced.len())]
                    #[invariant((^hasher).hashing_state() == HasherSpec::hash_slice(produced, (*hasher).hashing_state()))]
                    for piece in data {
                        piece.hash(hasher)
                    }
                }
            }

            trait core::hash::Hasher: HasherSpec {
                #[ensures(result == self.hashing_state().finish())]
                fn finish(&self) -> u64;

                #[ensures((^self).hashing_state() == (*self).hashing_state().write(x@))]
                fn write(&mut self, x: &[u8]);

                #[ensures((^self).hashing_state() == (*self).hashing_state().write_u8(x))]
                fn write_u8(&mut self, x: u8);

                #[ensures((^self).hashing_state() == (*self).hashing_state().write_u16(x))]
                fn write_u16(&mut self, x: u16);

                #[ensures((^self).hashing_state() == (*self).hashing_state().write_u32(x))]
                fn write_u32(&mut self, x: u32);

                #[ensures((^self).hashing_state() == (*self).hashing_state().write_u64(x))]
                fn write_u64(&mut self, x: u64);

                #[ensures((^self).hashing_state() == (*self).hashing_state().write_u128(x))]
                fn write_u128(&mut self, x: u128);

                #[ensures((^self).hashing_state() == (*self).hashing_state().write_usize(x))]
                fn write_usize(&mut self, x: usize);

                #[ensures((^self).hashing_state() == (*self).hashing_state().write_i8(x))]
                fn write_i8(&mut self, x: i8);

                #[ensures((^self).hashing_state() == (*self).hashing_state().write_i16(x))]
                fn write_i16(&mut self, x: i16);

                #[ensures((^self).hashing_state() == (*self).hashing_state().write_i32(x))]
                fn write_i32(&mut self, x: i32);

                #[ensures((^self).hashing_state() == (*self).hashing_state().write_i64(x))]
                fn write_i64(&mut self, x: i64);

                #[ensures((^self).hashing_state() == (*self).hashing_state().write_i128(x))]
                fn write_i128(&mut self, x: i128);

                #[ensures((^self).hashing_state() == (*self).hashing_state().write_isize(x))]
                fn write_isize(&mut self, x: isize);

                #[ensures((^self).hashing_state() == (*self).hashing_state().write_str(x@))]
                fn write_str(&mut self, x: &str);

                #[cfg(feature = "nightly")]
                fn write_length_prefix(&mut self, x: usize);
            }

            trait core::hash::BuildHasher: BuildHasherSpec where Self::Hasher: HasherSpec {
                #[ensures(result.hashing_state() == self.hashing_state())]
                fn build_hasher(&self) -> Self::Hasher;
            }
        }
    }
}

// Just forwards to a single method
macro_rules! trivial_hash {
    ($t:ty, $method:ident) => {
        impl HashSpec for $t {
            #[ensures(forall<x: Self> x.deep_model() == self.deep_model() ==> x.hash_log(h) == result)]
            #[logic]
            fn hash_log<H: HasherLogic>(self, h: H) -> H {
                h.$method(self)
            }
        }

        extern_spec! {
            impl Hash for $t {
                #[ensures((^hasher).hashing_state() == self.hash_log((*hasher).hashing_state()))]
                fn hash<H: core::hash::Hasher + HasherSpec>(&self, hasher: &mut H) {
                    hasher.$method(*self)
                }
            }
        }
    }
}

trivial_hash!(u8, write_u8);
trivial_hash!(u16, write_u16);
trivial_hash!(u32, write_u32);
trivial_hash!(u64, write_u64);
trivial_hash!(u128, write_u128);
trivial_hash!(usize, write_usize);
trivial_hash!(i8, write_i8);
trivial_hash!(i16, write_i16);
trivial_hash!(i32, write_i32);
trivial_hash!(i64, write_i64);
trivial_hash!(i128, write_i128);
trivial_hash!(isize, write_isize);

impl<T: HashSpec> HashSpec for &'_ T {
    #[ensures(forall<x: Self> x.deep_model() == self.deep_model() ==> x.hash_log(h) == result)]
    #[logic]
    fn hash_log<H: HasherLogic>(self, h: H) -> H {
        (*self).hash_log(h)
    }
}

extern_spec! {
    impl<T: Hash> Hash for &'_ T {
        #[ensures((^hasher).hashing_state() == self.hash_log((*hasher).hashing_state()))]
        fn hash<H: core::hash::Hasher + HasherSpec>(&self, hasher: &mut H) {
            (*self).hash(hasher)
        }
    }
}

impl<T: HashSpec> HashSpec for &'_ mut T {
    #[ensures(forall<x: Self> x.deep_model() == self.deep_model() ==> x.hash_log(h) == result)]
    #[logic]
    fn hash_log<H: HasherLogic>(self, h: H) -> H {
        (*self).hash_log(h)
    }
}

extern_spec! {
    impl<T: Hash> Hash for &'_ mut T {
        #[ensures((^hasher).hashing_state() == self.hash_log((*hasher).hashing_state()))]
        fn hash<H: core::hash::Hasher + HasherSpec>(&self, hasher: &mut H) {
            (*self).hash(hasher)
        }
    }
}

impl HashSpec for bool {
    #[ensures(forall<x: Self> x.deep_model() == self.deep_model() ==> x.hash_log(h) == result)]
    #[logic]
    fn hash_log<H: HasherLogic>(self, h: H) -> H {
        h.write_u8(self as u8)
    }
}

extern_spec! {
    impl Hash for bool {
        #[ensures((^hasher).hashing_state() == self.hash_log((*hasher).hashing_state()))]
        fn hash<H: core::hash::Hasher + HasherSpec>(&self, hasher: &mut H) {
            hasher.write_u8(*self as u8)
        }
    }
}

impl HashSpec for &'_ str {
    #[ensures(forall<x: Self> x.deep_model() == self.deep_model() ==> x.hash_log(h) == result)]
    #[logic]
    fn hash_log<H: HasherLogic>(self, h: H) -> H {
        h.write_str(self)
    }
}

extern_spec! {
    impl Hash for &'_ str {
        #[ensures((^hasher).hashing_state() == self.hash_log((*hasher).hashing_state()))]
        fn hash<H: core::hash::Hasher + HasherSpec>(&self, hasher: &mut H) {
            hasher.write_str(*self)
        }
    }
}

impl<T: HashSpec> HashSpec for &'_ [T] {
    #[ensures(forall<x: Self> x.deep_model() == self.deep_model() ==> x.hash_log(h) == result)]
    #[logic]
    fn hash_log<H: HasherLogic>(self, h: H) -> H {
        HashSpec::hash_slice(self.view(), h.write_length_prefix(self.view().len()))
    }
}

extern_spec! {
    impl<T: Hash + HashSpec> Hash for &'_ [T] {
        #[ensures((^hasher).hashing_state() == self.hash_log((*hasher).hashing_state()))]
        fn hash<H: core::hash::Hasher + HasherSpec>(&self, hasher: &mut H) {
            hasher.write_length_prefix(*self);
            Hash::hash_slice(self, hasher);
        }
    }
}

use crate::prelude::*;
use core::mem::*;

impl<T> View for MaybeUninit<T> {
    type ViewTy = Option<T>;

    #[logic(opaque)]
    fn view(self) -> Option<T> {
        dead
    }
}

extern_spec! {
    mod core {
        mod mem {
            #[check(ghost)]
            fn discriminant<T>(v: &T) -> Discriminant<T>;

            #[check(ghost)]
            #[ensures(^dest == src)]
            #[ensures(result == *dest)]
            fn replace<T>(dest: &mut T, src: T) -> T {
                let mut src = src;
                swap(dest, &mut src);
                src
            }

            #[check(ghost)]
            #[ensures(^x == *y)]
            #[ensures(^y == *x)]
            fn swap<T>(x: &mut T, y: &mut T);

            #[ensures(result == *dest)]
            #[ensures(T::default.postcondition((), ^dest, mode!()))]
            fn take<T: Default>(dest: &mut T) -> T {
                replace(dest, T::default())
            }

            #[check(ghost)]
            #[ensures(resolve(t))]
            fn drop<T>(t: T) {}

            #[check(ghost)]
            #[ensures(resolve(t))]
            fn forget<T>(t: T) {}

            // This is not `#[check(ghost)]` because `size_of` overflows are only caught at codegen time
            // which ghost code doesn't reach.
            #[check(terminates)]
            #[ensures(result@ == size_of_logic::<T>())]
            fn size_of<T>() -> usize;

            // This is not `#[check(ghost)]` because `size_of_val` overflows are only caught at codegen time
            // which ghost code doesn't reach.
            #[check(terminates)]
            #[ensures(result@ == size_of_val_logic::<T>(*val))]
            fn size_of_val<T: ?Sized>(val: &T) -> usize;

            // This is not `#[check(ghost)]` because `align_of` overflows are only caught at codegen time
            // which ghost code doesn't reach.
            //
            // Alignment values may range from 1 to 2^29
            // ([source](https://doc.rust-lang.org/reference/type-layout.html#r-layout.repr.alignment.constraint-alignment)),
            // which may overflow on 16-bit archs.
            #[check(terminates)]
            #[logic_alias(align_of_logic::<T>())]
            fn align_of<T>() -> usize;
        }
    }

    impl<T> MaybeUninit<T> {
        #[ensures(result@ == Some(val))]
        #[check(ghost)]
        fn new(val: T) -> Self;

        #[ensures(result@ == None)]
        #[check(ghost)]
        fn uninit() -> Self;

        #[requires(self@ == None)] // NOTE: we could allow calling this on an initialized `MaybeUninit`, but this would leak the contents.
        #[ensures(*result == val)]
        #[ensures((^self)@ == Some(^result))]
        #[check(ghost)]
        fn write(&mut self, val: T) -> &mut T;

        #[requires(self@ != None)]
        #[ensures(self@ == Some(result))]
        #[check(ghost)]
        const unsafe fn assume_init(self) -> T;

        #[requires(self@ != None)]
        #[ensures((^self)@ == None)]
        #[check(ghost)]
        unsafe fn assume_init_drop(&mut self);

        #[requires(self@ != None)]
        #[ensures(self@ == Some(*result))]
        #[check(ghost)]
        const unsafe fn assume_init_ref(&self) -> &T;

        #[requires(self@ != None)]
        #[ensures((*self)@ == Some(*result) && (^self)@ == Some(^result))]
        #[check(ghost)]
        const unsafe fn assume_init_mut(&mut self) -> &mut T;
    }

     impl<T> [MaybeUninit<T>] {
        #[check(ghost)]
        #[requires(forall<i> 0 <= i && i < self@.len() ==> self[i]@ != None)]
        #[ensures(self@.len() == result@.len())]
        #[ensures(forall<i> 0 <= i && i < self@.len() ==> self[i]@ == Some(result[i]))]
        unsafe fn assume_init_ref(&self) -> &[T];

        #[check(ghost)]
        #[requires(forall<i> 0 <= i && i < self@.len() ==> (*self)[i]@ != None)]
        #[ensures((*self)@.len() == (*result)@.len())]
        #[ensures((^self)@.len() == (^result)@.len())]
        #[ensures((*result)@.len() == (^result)@.len())]
        #[ensures(forall<i> 0 <= i && i < self@.len() ==> (*self)[i]@ == Some((*result)[i]))]
        #[ensures(forall<i> 0 <= i && i < self@.len() ==> (^self)[i]@ == Some((^result)[i]))]
        unsafe fn assume_init_mut(&mut self) -> &mut [T];

        #[check(ghost)]
        #[requires(self@.len() == src@.len())]
        #[ensures((*self)@.len() == (*result)@.len())]
        #[ensures((^self)@.len() == (^result)@.len())]
        #[ensures((*result)@.len() == (^result)@.len())]
        #[ensures(forall<i> 0 <= i && i < self@.len() ==> (^self)[i]@ == Some((^result)[i]))]
        #[ensures(forall<i> 0 <= i && i < self@.len() ==> src[i] == (*result)[i])]
        fn write_copy_of_slice<'a>(&'a mut self, src: &[T]) -> &'a mut [T] where T: Copy;
    }
}

/// [`size_of`] as a logic `Int` value.
///
/// The definition of `size_of_logic` guarantees at least the following, based
/// on the documentation of [`size_of`]:
///
/// - `()`, `bool`, `char`, primitive integers and floats are known constants.
/// - For `T: Sized`, the pointer and reference types `*const T`, `*mut T`,
///   `&T`, `&mut T`, `Box<T>`, `Option<&T>`, `Option<&mut T>`, and
///   `Option<Box<T>>` have the same size as `usize`.
/// - `[T; N]` has size `N * size_of_logic::<T>()`.
///
/// See also [the Rust Reference section on Type Layout][RRTL].
///
/// # Stability of `size_of_logic`
///
/// Note that the size of `usize`, references, pointers… is platform-dependent:
/// if you want to verify your code against a specific architecture, you need to
/// use Creusot with the exact same architecture.
///
/// Additionally, for `repr(Rust)` types, the value of `size_of`/`size_of_logic`
/// is not guaranteed to stay the same across compilations.
///
/// [`size_of`]: https://doc.rust-lang.org/std/mem/fn.size_of.html
/// [RRTL]: https://doc.rust-lang.org/stable/reference/type-layout.html
#[trusted]
#[logic(open, inline)]
#[intrinsic("size_of_logic")]
#[ensures(0 <= result)]
pub fn size_of_logic<T>() -> Int {
    dead
}

/// [`size_of_val`] as a logic `Int` value.
#[trusted]
#[logic(open, inline)]
#[allow(unused_variables)]
#[intrinsic("size_of_val_logic")]
#[ensures(0 <= result)]
pub fn size_of_val_logic<T: ?Sized>(val: T) -> Int {
    dead
}

#[allow(dead_code)]
#[logic]
#[allow(unused_variables)]
#[intrinsic("size_of_val_logic_sized")]
fn size_of_val_logic_sized<T>(val: T) -> Int {
    size_of_logic::<T>()
}

#[allow(dead_code)]
#[logic]
#[intrinsic("size_of_val_logic_slice")]
fn size_of_val_logic_slice<T>(val: [T]) -> Int {
    pearlite! { size_of_logic::<T>() * val@.len() }
}

#[allow(dead_code)]
#[logic]
#[intrinsic("size_of_val_logic_str")]
fn size_of_val_logic_str(val: str) -> Int {
    pearlite! { val@.to_bytes().len() }
}

/// [`align_of`] as a logic `Int` value.
///
/// [`align_of`]: https://doc.rust-lang.org/std/mem/fn.align_of.html
#[trusted]
#[logic(open, inline)]
#[intrinsic("align_of_logic")]
#[ensures(0usize != result && result & (result - 1usize) == 0usize)]
#[ensures(size_of_logic::<T>() % result@ == 0)]
pub fn align_of_logic<T>() -> usize {
    dead
}

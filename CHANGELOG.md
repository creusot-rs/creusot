# Changelog

Creusot is a verification tool for safe Rust programs. Using Creusot you can prove -- formally -- that your Rust program behaves in a specific manner.

Creusot allows you to annotate your code using *contracts* which describe correctness conditions for your program. Creusot then uses SMT solvers to check that these contracts hold for all possible runs of the program. All of this is done statically without running your program, and contracts are erased at compilation time.

Creusot is currently best suited for the verification of code like data-structures or algorithm implementations, and less so for systems which interact heavily with the outside world. Notable projects using Creusot include the [CreuSAT](https://github.com/sarsko/creusat) verified SAT solver and the [Sprout](https://github.com/xldenis/cdsat) SMT solver.

**Creusot is still very experimental software, you should expect some obscure crashes and missing features.**

<!-- next-header -->

## [Unreleased] - ReleaseDate

## [0.16.0] - 2026-12-02

## [0.16.0] - 2026-12-02

### `creusot-std`

- [Add occurrence count to `Seq`](https://github.com/creusot-rs/creusot/pull/2373)
- [Implementation of `View` for `Seq<T>`](https://github.com/creusot-rs/creusot/pull/2416)
- [Fix specs of `Result::cloned`, `vec::from_elem`, and `slice::fill`](https://github.com/creusot-rs/creusot/pull/2391)
- [Fix `Send` for `NonAtomicInvariant`](https://github.com/creusot-rs/creusot/pull/2405)
- [Dedicated functions for reals `0` and `1`](https://github.com/creusot-rs/creusot/pull/2399)
- [Move `injective_to_utf8` to a `CharExt` method](https://github.com/creusot-rs/creusot/pull/2398)
- [Add some more specs and derives of `core::cmp` traits](https://github.com/creusot-rs/creusot/pull/2358)
- [Add specs for `Index` and `IndexMut` for `[T; N]`](https://github.com/creusot-rs/creusot/pull/2397)
- [Remove spec of `ptr::read_volatile`](https://github.com/creusot-rs/creusot/pull/2388)
- [`try_update` for SeqCst atomics](https://github.com/creusot-rs/creusot/pull/2386)
- [Specs for `slice::fill` and `slice::fill_with`](https://github.com/creusot-rs/creusot/pull/2385)
- [Convert `Int` to machine integers](https://github.com/creusot-rs/creusot/pull/2379)
- [Fix specs of `saturating_div` and `min`](https://github.com/creusot-rs/creusot/pull/2371)
- [Fix specs of `leading_ones` and `trailing_ones`](https://github.com/creusot-rs/creusot/pull/2370)

### Toolchain

- [Reduce RAM used to run Why3 tests](https://github.com/creusot-rs/creusot/pull/2414)
- [Add static version of Z3](https://github.com/creusot-rs/creusot/pull/2410)
- [Add static version of CVC5](https://github.com/creusot-rs/creusot/pull/2409)
- [Add static version of CVC4](https://github.com/creusot-rs/creusot/pull/2404)
- [Support for Colibri2](https://github.com/creusot-rs/creusot/pull/2400)
- [Upgrade toolchain to nightly-2026-10-26](https://github.com/creusot-rs/creusot/pull/2372)

### Bug fixes

- [Always ignore `let _ = ...` when translating from pearlite to Why3.](https://github.com/creusot-rs/creusot/pull/2418)
- [Fix mapping closure type inference](https://github.com/creusot-rs/creusot/pull/2419)
- [erasure: Add fn declarations in `erase!`](https://github.com/creusot-rs/creusot/pull/2406)
- [Detect non-call uses of `Tokens::new`](https://github.com/creusot-rs/creusot/pull/2389)

## [0.15.0] - 2026-11-10

### Features

- [**Logical functions aliases**](https://github.com/creusot-rs/creusot/pull/2218)
- [**Improve visibility handling in `DeepModel` derive**](https://github.com/creusot-rs/creusot/pull/2313)
- [Introduce pattern in lowering of ensures triggers](https://github.com/creusot-rs/creusot/pull/2319)
- [Indirect triggers](https://github.com/creusot-rs/creusot/pull/2303)
- [Support big int literals in pearlite](https://github.com/creusot-rs/creusot/pull/2320)

### `creusot-std`

- [Rename module `cell::permcell` to `cell::pcell`](https://github.com/creusot-rs/creusot/pull/2357)
- [Implement `DerefLogic` for `Rc` & co](https://github.com/creusot-rs/creusot/pull/2336)
- [Implement `discriminant_value`](https://github.com/creusot-rs/creusot/pull/2333)
- [Say that `VecDeque::index_mut` leaves the other elements alone](https://github.com/creusot-rs/creusot/pull/2346)
- [Add/improve a bunch of std specs](https://github.com/creusot-rs/creusot/pull/2337)
    + `PartialOrdLogic` for `()`
    + Extern specs of `Div` and `Rem` for unsigned integers
    + Extern specs of `is_positive`, `is_negative`, `unsigned_abs`, `signum`, `abs`
    + Extern specs of `TryFrom` between signed and unsigned integers
    + Allow calling slice functions in ghost code: `get`, `get_mut`, `get_unchecked`, `get_unchecked_mut`
    + Make `str::deep_model` and `String::deep_model` into `logic(open, inline)`
    + Extern specs of `str::is_ascii`, `str::as_bytes`, and `str::from_utf8_unchecked`
- [Reorganize/rename lemmas on sequence and add new ones](https://github.com/creusot-rs/creusot/pull/2339)
- [Use only guarded borrows in `NonAtomicInvariant`](https://github.com/creusot-rs/creusot/pull/2328)
- [Add an extern_spec for `Vec::is_empty`](https://github.com/creusot-rs/creusot/pull/2330)
- [Move `NthBitLogic` to `num.rs`: it is not a trait that overloads a notation, so it should not be in `ops.rs`](https://github.com/creusot-rs/creusot/pull/2325)
- [Fix definition of `upper_bound`](https://github.com/creusot-rs/creusot/pull/2323)
- [Support user preconditions for logic ops](https://github.com/creusot-rs/creusot/pull/2321)
- [Add specifications for some split functions of slices](https://github.com/creusot-rs/creusot/pull/2315)
- [Use `()` instead of `None` in committer when there is no ordering](https://github.com/creusot-rs/creusot/pull/2312)
- [Add ghost functions `Committer::{val_load, val_store}`](https://github.com/creusot-rs/creusot/pull/2296)

### Toolchain

- [Bump Z3 to version 5.3.2](https://github.com/creusot-rs/creusot/pull/2342)
- [Bump Why3find](https://github.com/creusot-rs/creusot/pull/2351) (+ [#2356](https://github.com/creusot-rs/creusot/pull/2356))

### Bug fixes

- [Change the VCGen for closures in Pearlite](https://github.com/creusot-rs/creusot/pull/2361)
- [Fix restricted visibility handling in `DeepModel`'s derive macro](https://github.com/creusot-rs/creusot/pull/2309)
- [Use logic aliases to get rid of the purity hack in validate](https://github.com/creusot-rs/creusot/pull/2317)
- [Rename Rust identifiers that are Coma keywords](https://github.com/creusot-rs/creusot/pull/2345)
- [A few cleanups in the handling of switch terminators](https://github.com/creusot-rs/creusot/pull/2335)
- [erasure: Correctly handle reordering of record fields](https://github.com/creusot-rs/creusot/pull/2334)
- [Remove special case for rustdoc and the next trait solver](https://github.com/creusot-rs/creusot/pull/2332)
- [Make the vcgen emit useful postconditions for logical closures](https://github.com/creusot-rs/creusot/pull/2329)
- [Respect the `CARGO_HOME` env variable](https://github.com/creusot-rs/creusot/pull/2316)
- [Support of `rust-analyzer` in Nix](https://github.com/creusot-rs/creusot/pull/2304)

## [0.14.0] - 2026-10-12

### Features

- [**Logic vcgen improvements**](https://github.com/creusot-rs/creusot/pull/2288)

    + Snapshots now assert pre- and postconditions of logic functions calls. This enables "applying" lemmas inside programs.
    + Snapshot of mappings can also be used to prove universally quantified propositions.

- [**Precise span tracking for better go-to-definition in rust-analyzer**](https://github.com/creusot-rs/creusot/pull/2272)
- [Document rust-analyzer configuration](https://github.com/creusot-rs/creusot/pull/2299)
- [implement alternative pearlite quantifier syntax](https://github.com/creusot-rs/creusot/pull/2301)
- [erasure: Handle pointer unsizing and ghost assignments](https://github.com/creusot-rs/creusot/pull/2289)
- [`logic(indirect)` attribute](https://github.com/creusot-rs/creusot/pull/2282)
- [Support constructor closures](https://github.com/creusot-rs/creusot/pull/2230)

### creusot-std

- [**Guarded borrows**](https://github.com/creusot-rs/creusot/pull/2243) (+ fixes [#2253](https://github.com/creusot-rs/creusot/pull/2253), defunctionalize [#2281](https://github.com/creusot-rs/creusot/pull/2281))
- [Add `const` to `snapshot_from_fn`](https://github.com/creusot-rs/creusot/pull/2293)
- [Add specification for slice `is_empty`](https://github.com/creusot-rs/creusot/pull/2287)
- [Renaming : `PermCell` -> `PCell`](https://github.com/creusot-rs/creusot/pull/2284)
- [Make the type `auth::Fragment` opaque](https://github.com/creusot-rs/creusot/pull/2278)
- [Add specification for the `TryInto` blanket impl](https://github.com/creusot-rs/creusot/pull/2275)
- [Thread tokens](https://github.com/creusot-rs/creusot/pull/2261)
- [Improve extern spec of `[T]::split_at_mut`](https://github.com/creusot-rs/creusot/pull/2267) (+ fixes [#2271](https://github.com/creusot-rs/creusot/pull/2271))
- [Add specification for `TryFrom` for arrays&co](https://github.com/creusot-rs/creusot/pull/2269)
- [Add/improve extern specs of slice](https://github.com/creusot-rs/creusot/pull/2263)
- [Add specs for `Wrapping` arithmetic operators](https://github.com/creusot-rs/creusot/pull/2196)
- [Make `FSet::unions` opaque](https://github.com/creusot-rs/creusot/pull/2262)
- [Add `extern_spec` for `NonZero`](https://github.com/creusot-rs/creusot/pull/2220)
- [`Ghost::new_logic` is the identity](https://github.com/creusot-rs/creusot/pull/2238)
- [Make the spec of `FMap::is_empty` coherent with its ghost counterpart](https://github.com/creusot-rs/creusot/pull/2237)
- [Add `OrdLogic` for `(A, B)`](https://github.com/creusot-rs/creusot/pull/2216)

### Fixes

- [More accurate error message for improper uses of dead](https://github.com/creusot-rs/creusot/pull/2297)
- [Do not check that additional predicates are verified in `#[trusted]` context](https://github.com/creusot-rs/creusot/pull/2276)
- [Relax the requirements on `ghost!` in `ghost!`](https://github.com/creusot-rs/creusot/pull/2273)
- [Enforce purity check in extern specs](https://github.com/creusot-rs/creusot/pull/2260)
- [Fix #2254, by checking trait impl additional predicates in the validation phase, before termination](https://github.com/creusot-rs/creusot/pull/2257)
- [Cleanup the resolution logic, and fix a small bug where places may get resolved after a function call instead of before](https://github.com/creusot-rs/creusot/pull/2242)
- [Use `core::iter` instead of `std::iter` in proc macro for for loop.](https://github.com/creusot-rs/creusot/pull/2240)
- [Use number of cores as default parallelism](https://github.com/creusot-rs/creusot/pull/2236)
- [Properly error on async](https://github.com/creusot-rs/creusot/pull/2214)

### Toolchain

- [Bump prover versions](https://github.com/creusot-rs/creusot/pull/2294)
- [Add prover profiles limited to trigger-based quantifier instantiation](https://github.com/creusot-rs/creusot/pull/2283)
- [Fix syn dependency version requirement](https://github.com/creusot-rs/creusot/pull/2268)
- [Bump why3](https://github.com/creusot-rs/creusot/pull/2256)
- [Upgrade Why3 and Why3find](https://github.com/creusot-rs/creusot/pull/2221)
- [Add `aarch64-darwin` support in Nix](https://github.com/creusot-rs/creusot/pull/2252)
- [Support aarch64 Linux in creusot-install](https://github.com/creusot-rs/creusot/pull/2225)
- [Upgrade toolchain to 2026-08-03 and adapt tests to new Cargo build dir layout](https://github.com/creusot-rs/creusot/pull/2215)

### Concurrency examples

- [Add spin lock example.](https://github.com/creusot-rs/creusot/pull/2075)
- [Add a simple relaxed variant](https://github.com/creusot-rs/creusot/pull/2251)
- [Add message passing's "`rlx_options`" variant](https://github.com/creusot-rs/creusot/pull/2247)
- [Add simplified version of `std::sync::mpmc`](https://github.com/creusot-rs/creusot/pull/2245)

## [0.13.0] - 2026-07-27

### creusot-std

- [RA requirements, semi-lattice RA, `FMapKeyLocalUpdate`, Atomic API](https://github.com/creusot-rs/creusot/pull/2209)
- [Allow pointers to non-static content to be used in atomics.](https://github.com/creusot-rs/creusot/pull/2202)
- [Add external specifications for traits `AsRef` and `AsMut`](https://github.com/creusot-rs/creusot/pull/2191)
- [Make num-rational dependency optional](https://github.com/creusot-rs/creusot/pull/2189)
- [Remove the specialized extern spec for `Option<T>::partial_eq`](https://github.com/creusot-rs/creusot/pull/2178)
- [**Add `PartialOrdLogic`**](https://github.com/creusot-rs/creusot/pull/2174)
- [Disjointness of shared permissions](https://github.com/creusot-rs/creusot/pull/2166)
- [Add extern specs for `From` and `FromIterator` on strings](https://github.com/creusot-rs/creusot/pull/2165)
- [Add `Seq::insert`](https://github.com/creusot-rs/creusot/pull/2160) (now `Seq::insert_ghost`, cf. [#2173](https://github.com/creusot-rs/creusot/pull/2173))
- [Add specs for bitwise operations on references](https://github.com/creusot-rs/creusot/pull/2158)
- [Add `logic::any` and `logic::try_such_that`](https://github.com/creusot-rs/creusot/pull/2152)
- [Add `Chain` iterator](https://github.com/creusot-rs/creusot/pull/2148)

### Prelude

- [Merge `Slice` module in prelude into `SliceOps`, so that the invariant does not depends on `UInt` module in bitwise mode](https://github.com/creusot-rs/creusot/pull/2195)
- [Fix upper bound of integer shift operations in Coma prelude](https://github.com/creusot-rs/creusot/pull/2190)
- [Fix bounds of `Int$bits_count$BW` in Coma prelude](https://github.com/creusot-rs/creusot/pull/2188)
- [Fix `char` upper bound in Coma prelude](https://github.com/creusot-rs/creusot/pull/2185)

### Misc fixes

- [Add new crate kinds dylib and cdylib](https://github.com/creusot-rs/creusot/pull/2201)
- [Fix translation of const to respect visibility](https://github.com/creusot-rs/creusot/pull/2076)
- [**Detect recursion between logic functions and non-terminating program functions or const items**](https://github.com/creusot-rs/creusot/pull/2194)
- [Debug `extern_spec!`](https://github.com/creusot-rs/creusot/pull/2192)
- [Refine `size_of_logic`](https://github.com/creusot-rs/creusot/pull/2180)
- [Do not warn for unspecified extern trait](https://github.com/creusot-rs/creusot/pull/2183)
- [Weaken the autoloading mechanism of laws](https://github.com/creusot-rs/creusot/pull/2175)
- [Proper handling of builtin trait impls instead of ICE-ing](https://github.com/creusot-rs/creusot/pull/2171)
- [Harden `extern_spec`](https://github.com/creusot-rs/creusot/pull/2170)
- [Whitelist common traits used with dyn](https://github.com/creusot-rs/creusot/pull/2168)
- [Partially fix translation of non-trivial format strings](https://github.com/creusot-rs/creusot/pull/2140)

### Toolchain

- [Update to Nix 26.05](https://github.com/creusot-rs/creusot/pull/2204)
- [Update toolchain to nightly-2026-06-22](https://github.com/creusot-rs/creusot/pull/2155)
- [Update Why3](https://github.com/creusot-rs/creusot/pull/2141)

## [0.12.0] - 2026-06-12

## cargo-creusot

- [**Run provers by default, add `--only=(coma|prove)` option**](https://github.com/creusot-rs/creusot/pull/2056)
- [**New setup for dev versions of Creusot**](https://github.com/creusot-rs/creusot/pull/2116) (also [#2106](https://github.com/creusot-rs/creusot/pull/2106))
- [Move solvers to separate Why3 conf file](https://github.com/creusot-rs/creusot/pull/2126)
- [Fixes for verifying a static nostd library](https://github.com/creusot-rs/creusot/pull/2124)
- [Pass `--no-autodetect-provers` to why3find](https://github.com/creusot-rs/creusot/pull/2107)
- [Fix crash when verif doesn't exist](https://github.com/creusot-rs/creusot/pull/2079)
- [Fix version parsing of Alt-Ergo for the free version](https://github.com/creusot-rs/creusot/pull/2130)

## creusot

- [**Support mutually recursive program functions**](https://github.com/creusot-rs/creusot/pull/2026)
- [**Termination check: handle recursion through proof trees and add recursive types check**](https://github.com/creusot-rs/creusot/pull/2006)
- [Fix vcgen of int casts](https://github.com/creusot-rs/creusot/pull/2143)
- [Check traits that are recursive via bounds of their associated types](https://github.com/creusot-rs/creusot/pull/2131)
- [Fix sorting of modules](https://github.com/creusot-rs/creusot/pull/2109) (also [#2087](https://github.com/creusot-rs/creusot/pull/2087))
- [Do not error on trusted static declarations.](https://github.com/creusot-rs/creusot/pull/2084)
- [Consider that items are trusted as soon as their parents are in more cases.](https://github.com/creusot-rs/creusot/pull/2083)
- [New `#[builtin("identity")]` annotation for types, instructing Creusot to translate this type transparently.](https://github.com/creusot-rs/creusot/pull/2070)
- [Exit when additional predicates from extern specs cannot be fulfilled](https://github.com/creusot-rs/creusot/pull/2060)
- [Remove option `simple_trigger`. Use a trigger for the spec and def axiom of every logic function](https://github.com/creusot-rs/creusot/pull/2051)
- [Fix translation of const](https://github.com/creusot-rs/creusot/pull/2054)
- [Fix instantiation of types of consts](https://github.com/creusot-rs/creusot/pull/2053)
- [Opacity check: make sure we traverse all subexpressions.](https://github.com/creusot-rs/creusot/pull/2049)

## Dependencies

- [**creusot-std: Use the same dependencies in Rust builds as in Creusot builds by default**](https://github.com/creusot-rs/creusot/pull/2137)
- [**Do not depend on crate `alloc` in `no_std` mode**, by refactoring the use of the `Perm` type.](https://github.com/creusot-rs/creusot/pull/2088) (also [#2091](https://github.com/creusot-rs/creusot/pull/2091))
- [Add version numbers in `creusot_why3.conf`](https://github.com/creusot-rs/creusot/pull/2142)
- [Upgrade toolchain to nightly-2026-04-21](https://github.com/creusot-rs/creusot/pull/2052)
- [Add Alt-Ergo Free in the flake](https://github.com/creusot-rs/creusot/pull/2035)

## creusot-std

### Iterators, ranges, sequences

- [**New specification scheme for `FromIterator`**](https://github.com/creusot-rs/creusot/pull/2114)
- [Cleanup `DoubleEndedIterator` and related specifications](https://github.com/creusot-rs/creusot/pull/2145)
- [Add external specifications for `ExactSizeIterator` implementation of `Iter`](https://github.com/creusot-rs/creusot/pull/2119)
- [`OrdLogic` for sequences, based on lexicographic ordering.](https://github.com/creusot-rs/creusot/pull/2122)
- [Implement `SliceIndexSpec` for intervals](https://github.com/creusot-rs/creusot/pull/2112)
- [Use fully qualified syntax with core for unfolding `a..=b` in Pearlite, to make it compatible with `no_std` mode and even if the prelude is not loaded.](https://github.com/creusot-rs/creusot/pull/2113)
- [Add support for `as_slice` for `Iter` and `IterMut`](https://github.com/creusot-rs/creusot/pull/2092)
- [Support `DoubleEndedIterator` slice](https://github.com/creusot-rs/creusot/pull/2086)
- [Extern spec for `bool::then` and `bool::then_some`](https://github.com/creusot-rs/creusot/pull/2050)

### Ghosts, pointers, atomics

- [**Add lifetime logic to Creusot**](https://github.com/creusot-rs/creusot/pull/2059)
- [A bit of refactoring in atomic orderings](https://github.com/creusot-rs/creusot/pull/2132)
- [Implement `RA` for tuples of size <= 4](https://github.com/creusot-rs/creusot/pull/2123)
- [split `Ghost` of tuples up to size 8](https://github.com/creusot-rs/creusot/pull/2108)
- [Add the method `GhostShared::to_ref`](https://github.com/creusot-rs/creusot/pull/2101)
- [Changes to `Rc`, to use it in `union_find`](https://github.com/creusot-rs/creusot/pull/2093)
- [A few more primitives to `SyncView`](https://github.com/creusot-rs/creusot/pull/2090)
- [`PermTarget::Value` is `Sized`. This avoids a lot of dereferencings in many places.](https://github.com/creusot-rs/creusot/pull/2089)
- [Specify `NonNull<T>`](https://github.com/creusot-rs/creusot/pull/2081)
- [Fixes for `FullBorrow` and `EndBorrow`](https://github.com/creusot-rs/creusot/pull/2082)
- [Lifetime logic fixes](https://github.com/creusot-rs/creusot/pull/2073)
- [Define the `GhostShared` type](https://github.com/creusot-rs/creusot/pull/2065)
- [Fixes to the axiomatization of atomics.](https://github.com/creusot-rs/creusot/pull/2068)
- [Trivial `Deref`/`DerefMut` extern specs.](https://github.com/creusot-rs/creusot/pull/2067)
- [Enforce `#[trusted]` on `Send`/`Sync` instances.](https://github.com/creusot-rs/creusot/pull/2066)
- [Atomic CAS operation + relaxed parallel add](https://github.com/creusot-rs/creusot/pull/2061)
- [Changes to `Protocol`](https://github.com/creusot-rs/creusot/pull/2057)

## [0.11.0] - 2026-04-20

### Language/CLI features

- [Allow naming of result in `#[ensures]`](https://github.com/creusot-rs/creusot/pull/1973)
- [cargo-creusot: Add `--why3find-arg` and `--dry-run` options](https://github.com/creusot-rs/creusot/pull/2007)

### `creusot-std`

#### Added

- [Add `SendPerm` and `SyncPerm` to allow implementing `Send` and `Sync` on `Perm` in external libraries](https://github.com/creusot-rs/creusot/pull/2030)
- [Add `sub_logic` law: `ptr - (ptr + ofs) == -ofs`](https://github.com/creusot-rs/creusot/pull/2021)
- [Define a `Positive` type for strictly positive integers](https://github.com/creusot-rs/creusot/pull/2017)
- [Add extern spec for `From` conversions between `&[T]`, `Box<[T]>` and `Vec<T>`](https://github.com/creusot-rs/creusot/pull/2010)
- [Add extern spec for `Into`, and `From` on `Box`, `Option`, and integers](https://github.com/creusot-rs/creusot/pull/2008)
- [Add extern spec for `std::hint::select_unpredictable`](https://github.com/creusot-rs/creusot/pull/1970)
- [Specify `<*const T>::cast_mut` and `<*mut T>::cast_const`](https://github.com/creusot-rs/creusot/pull/1968)
- [Add `fmap::Iter`](https://github.com/creusot-rs/creusot/pull/1964)
- [Add `Seq::{as_refs, as_muts, remove, extract, extend, eq_ref}` and refactor `Seq` iterators](https://github.com/creusot-rs/creusot/pull/1962)
- [Add extern specs for arithmetic operations](https://github.com/creusot-rs/creusot/pull/1960)
- [Add `AddAssign`, etc. for `Int`](https://github.com/creusot-rs/creusot/pull/1958)
- [Add extern spec for `Bound::copied`](https://github.com/creusot-rs/creusot/pull/1956)
- [Add pointer specs needed to verify slices](https://github.com/creusot-rs/creusot/pull/1534)
- [Cancelation and removing fragments](https://github.com/creusot-rs/creusot/pull/1996)
- [`RelAcq` version of `AtomicPtr`](https://github.com/creusot-rs/creusot/pull/1988)
- [Add other atomic types and update MP examples](https://github.com/creusot-rs/creusot/pull/1985)
- [Re-work the API for atomics](https://github.com/creusot-rs/creusot/pull/1982)
- ["Options" version of the relacq message passing example.](https://github.com/creusot-rs/creusot/pull/1977)
- [Add message passing example, in a relaxed memory setting](https://github.com/creusot-rs/creusot/pull/1976)
- [New version of message passing sc, using options instead of a big sum type](https://github.com/creusot-rs/creusot/pull/1974)
- [Add a sequentially-consistent message-passing example](https://github.com/creusot-rs/creusot/pull/1955)
- [Some improvement to resource algebras](https://github.com/creusot-rs/creusot/pull/1954)

#### Changed / Fixed

- [Rename `AddLogic::add` to `AddLogic::add_logic`, etc.](https://github.com/creusot-rs/creusot/pull/1959)
- [Fix a few soundness bugs discovered at VerifyThis.](https://github.com/creusot-rs/creusot/pull/2029)
- [Fix spec of `offset_logic`](https://github.com/creusot-rs/creusot/pull/2020)
- [Make `Tokens::split` take full ownership of `self`](https://github.com/creusot-rs/creusot/pull/2016)
- [Use absolute paths in `ord_laws_impl!`](https://github.com/creusot-rs/creusot/pull/2011)
- [Fix derive `Clone` for structs with no fields](https://github.com/creusot-rs/creusot/pull/1993)
- [Mapping should be contravariant](https://github.com/creusot-rs/creusot/pull/1981)
- [Fix extern spec of `RangeBounds`](https://github.com/creusot-rs/creusot/pull/1980)
- [Allow `Int::ne` in ghost code](https://github.com/creusot-rs/creusot/pull/1961)
- [doc: Fix doc links generated by extern_spec](https://github.com/creusot-rs/creusot/pull/1963)
- [Remove some manual tactics in `creusot-std`](https://github.com/creusot-rs/creusot/pull/1995)

### Compiler fixes

- [Add some spans and labels to slice primitives](https://github.com/creusot-rs/creusot/pull/2032)
- [Fix dependency tracking for polymorphic recursive functions](https://github.com/creusot-rs/creusot/pull/2024)
- [The `as` operator on integers should not add a precondition.](https://github.com/creusot-rs/creusot/pull/2005)
- [Normalize field types in `resolve` and `ty_inv`](https://github.com/creusot-rs/creusot/pull/1987)
- [Add check for opaque types](https://github.com/creusot-rs/creusot/pull/1984)
- [Improve erasure of function values](https://github.com/creusot-rs/creusot/pull/1971)
- [Improve erasure](https://github.com/creusot-rs/creusot/pull/1969): erase `Ghost` in result type to `()` and handle assignments
- [Fix termination checker](https://github.com/creusot-rs/creusot/pull/1967)
- [Fix a crash when typechecking snapshots failed](https://github.com/creusot-rs/creusot/pull/1953)
- [Use unique identifier for `--package` option of cargo creusot](https://github.com/creusot-rs/creusot/pull/2041)
- [Read `CREUSOT_STD` environment variable in `patch_dep` function](https://github.com/creusot-rs/creusot/pull/2033)
- [Improvements for bitwise mode](https://github.com/creusot-rs/creusot/pull/2045)

### Toolchain

- [Upgrade Why3find](https://github.com/creusot-rs/creusot/pull/2001)
- [Upgrade Why3](https://github.com/creusot-rs/creusot/pull/1978)
- [Update toolchain to nightly-2026-02-25](https://github.com/creusot-rs/creusot/pull/1952)
- [Pull why3find from creusot-rs mirror](https://github.com/creusot-rs/creusot/pull/2047)

### Communication

- [New domain creusot.rs](https://github.com/creusot-rs/creusot/pull/2000)

## [0.10.0] - 2026-02-24

## Main new features

- [Allow `#[trusted]` on `proof_assert`](https://github.com/creusot-rs/creusot/pull/1904)
- [Add assumptions for wildcard patterns on integer match](https://github.com/creusot-rs/creusot/pull/1899)
- [Add options to select packages in workspaces: `--package` and `default-members`](https://github.com/creusot-rs/creusot/pull/1945)

## `creusot-std`

- [Implement `OrdLogic` for `PositiveReal`](https://github.com/creusot-rs/creusot/pull/1938)
- [Add `DeepModel` for `str` and `String`](https://github.com/creusot-rs/creusot/pull/1946)
- [Make `NonAtomicInvariant` invariant and non-`Sync`](https://github.com/creusot-rs/creusot/pull/1941)
- [Specify `MaybeUninit`](https://github.com/creusot-rs/creusot/pull/1939)
- [Specify more methods on `Option`](https://github.com/creusot-rs/creusot/pull/1930)
- [Allow user implementation of `Plain`](https://github.com/creusot-rs/creusot/pull/1927)
- [Add requirements for Relaxed memory feature](https://github.com/creusot-rs/creusot/pull/1929)
- [Replace `FMap` iterators with `FMap`, hide `logic::{fmap, fset}`](https://github.com/creusot-rs/creusot/pull/1915) (+ [#1913](https://github.com/creusot-rs/creusot/pull/1913))
- [Pointer operations on `Rc` and `Arc`](https://github.com/creusot-rs/creusot/pull/1914)
- [Improve specs of bitwise operations](https://github.com/creusot-rs/creusot/pull/1839)
- [Total core fragment](https://github.com/creusot-rs/creusot/pull/1882)
- [`Map::produces` do not need to mention preconditions](https://github.com/creusot-rs/creusot/pull/1878)
- [Better automation for RAs](https://github.com/creusot-rs/creusot/pull/1877)

## Documentation and examples

- [Fix indentation of Pearlite terms in creusot doc](https://github.com/creusot-rs/creusot/pull/1944)
- [Improve doc of requires, ensures, and all kinds of invariants](https://github.com/creusot-rs/creusot/pull/1942)
- [Fix documentation of logical functions](https://github.com/creusot-rs/creusot/pull/1934)
- [Parallel add example: new version with n threads](https://github.com/creusot-rs/creusot/pull/1879)

## Cargo creusot

- [Improve labels of goals](https://github.com/creusot-rs/creusot/pull/1890)
- [Try Alt-ergo and Z3 before CVC5 and CVC4](https://github.com/creusot-rs/creusot/pull/1931)
- [Improve handling of `--package` option](https://github.com/creusot-rs/creusot/pull/1948)
- [Fix path to prelude in why3 invocation](https://github.com/creusot-rs/creusot/pull/1889)
- [Upgrade Why3 and Why3find](https://github.com/creusot-rs/creusot/pull/1897)
- [Update toolchain to 2026-01-29](https://github.com/creusot-rs/creusot/pull/1853)

## Install script

- [Add `--dry-run` option](https://github.com/creusot-rs/creusot/pull/1891)
- [Handle copying binaries over broken symlinks during installation](https://github.com/creusot-rs/creusot/pull/1943)

## Fixes

- [Fix translation of negative integer patterns](https://github.com/creusot-rs/creusot/pull/1901)
- [Fix dummy `ghost!`: don't insert `check(ghost)`](https://github.com/creusot-rs/creusot/pull/1918)
- [Remove dead locals: do not remove locals used in a `RValue::Ptr`](https://github.com/creusot-rs/creusot/pull/1926)

## [0.9.0] - 2026-01-10

### New features

- [**Loop invariants: infer type invariants**](https://github.com/creusot-rs/creusot/pull/1854)
- [Rename creusot-contracts to creusot-std](https://github.com/creusot-rs/creusot/pull/1868)
- [**Operations on `AtomicI32`**](https://github.com/creusot-rs/creusot/pull/1844)
- [**Ensure compatibility with `#![no_std]` projects**](https://github.com/creusot-rs/creusot/pull/1855)
- [Support ranges in `IndexLogic`](https://github.com/creusot-rs/creusot/pull/1858)
- [Refactor permission types](https://github.com/creusot-rs/creusot/pull/1859): add `Perm` type that factors out common logic between `PtrOwn` and `PermCellOwn`.
    - Rename `PtrOwn<T>` to `Perm<*const T>`
    - Rename `PermCellOwn` to `Perm<PermCell<T>>`
    - Rename `PtrOwn::ptr` and `PermCellOwn::id` to `Perm::ward`
- [Add `impl FromIteratorSpec<()> for ()`](https://github.com/creusot-rs/creusot/pull/1861)
- [Make the Why3 IDE strategy copy the Why3find strategy](https://github.com/creusot-rs/creusot/pull/1875)

### Install

- [Remove why3find install](https://github.com/creusot-rs/creusot/pull/1864): change the install location of the prelude

### Bugfix

- [Fix `check(terminates)` in the presence of trait aliases](https://github.com/creusot-rs/creusot/pull/1867)
- [Add inline to `MapInv` and `Map` logic methods](https://github.com/creusot-rs/creusot/pull/1873)

## [0.8.0] - 2025-12-12

### Tooling

- [Add Nix support](https://github.com/creusot-rs/creusot/pull/1843)
- [Allow setting path to creusot-contracts in cargo creusot new](https://github.com/creusot-rs/creusot/pull/1850)
- [Update toolchain to 2025-11-13](https://github.com/creusot-rs/creusot/pull/1820)
- [Update Why3](https://github.com/creusot-rs/creusot/pull/1830)

### Documentation

- [Document extern specs in generated documentation](https://github.com/creusot-rs/creusot/pull/1851)

### Improved spans

- [Add spans on function calls and operators](https://github.com/creusot-rs/creusot/pull/1833)
- [Improve handling of spans in Pearlite terms](https://github.com/creusot-rs/creusot/pull/1832)

### Error messages

- [Replace panic with proper error when trait resolution fails in normalize](https://github.com/creusot-rs/creusot/pull/1845)
- [Explicit error message when failing to copy file](https://github.com/creusot-rs/creusot/pull/1841)
- [Improve formatting of 'encountered a cycle' error message](https://github.com/creusot-rs/creusot/pull/1836)
- [Better error message when pattern matching on Int in Pearlite](https://github.com/creusot-rs/creusot/pull/1831)

### Other fixes

- [`FnGhost` uses now `FnOnce`/`Fn`/`FnMut` correctly](https://github.com/creusot-rs/creusot/pull/1847)
- [Change spec of `Seq::pop_front_ghost` to be friendlier to triggers](https://github.com/creusot-rs/creusot/pull/1842)
- [Limit the kinds of `DefId` that we consider for intrinsics](https://github.com/creusot-rs/creusot/pull/1829)

## [0.7.0] - 2025-11-03

### Features

- Improve generated names
    - [Generate better Coma names](https://github.com/creusot-rs/creusot/pull/1807)
    - [A bit of cleanup in generated names](https://github.com/creusot-rs/creusot/pull/1770)
- [Support for `@` patterns in pearlite](https://github.com/creusot-rs/creusot/pull/1801)
- [Add `#[erasure(_)]` for ghost functions](https://github.com/creusot-rs/creusot/pull/1759)
- [Add axioms for non-zero sized types (and restrict `PtrOwn::disjoint_lemma` to non-zero sized types)](https://github.com/creusot-rs/creusot/pull/1790)
- [Support for edition 2024](https://github.com/creusot-rs/creusot/pull/1765)

### Guide

- [Improve the documentation of logical functions](https://github.com/creusot-rs/creusot/pull/1758)
- [Add 'Known limitations' section](https://github.com/creusot-rs/creusot/pull/1791)

### `creusot-contracts`

- [Refactor namespaces in creusot-contracts, edition 2024 in tests](https://github.com/creusot-rs/creusot/pull/1803)
- [Document issue about `vec!`](https://github.com/creusot-rs/creusot/pull/1805)
- [Add `ptr` and `slice` methods](https://github.com/creusot-rs/creusot/pull/1789)
- [Index `Seq` with a pair of integers](https://github.com/creusot-rs/creusot/pull/1787)
- [Add `Seq::split_off_ghost`](https://github.com/creusot-rs/creusot/pull/1788)
- [Add `size_of_val_logic`](https://github.com/creusot-rs/creusot/pull/1783)
- [Implement `Index(Mut)` for `Seq`/`FMap`](https://github.com/creusot-rs/creusot/pull/1741)
- [Make `PtrOwn` opaque, and specify in its invariants that the underlying value verifies its invariant](https://github.com/creusot-rs/creusot/pull/1754)
- [Ghost iterators](https://github.com/creusot-rs/creusot/pull/1736)

#### Extern specs

- [Add more `extern_spec` of `From` impls for range types](https://github.com/creusot-rs/creusot/pull/1793)
- [Add `extern_spec` for `cast` and `is_multiple_of`](https://github.com/creusot-rs/creusot/pull/1779)
- [Add `extern_spec` for Range-related items](https://github.com/creusot-rs/creusot/pull/1772)
- [Add `extern_spec` for `intrinsics::{unreachable, assume}`](https://github.com/creusot-rs/creusot/pull/1761)
- [Add specs for `align_of`](https://github.com/creusot-rs/creusot/pull/1746)
- [Add `extern_spec` for `core::intrinsics::ub_checks`](https://github.com/creusot-rs/creusot/pull/1745)

### Toolchain

- [Move installation to `XDG_DATA_HOME`](https://github.com/creusot-rs/creusot/pull/1810)
- [Bump versions of dependencies](https://github.com/creusot-rs/creusot/pull/1757)
- [Update to nightly-2025-10-01](https://github.com/creusot-rs/creusot/pull/1752)

### Bug fixes

- [Substitute `self` and `Self` in more places in extern specs](https://github.com/creusot-rs/creusot/pull/1821)
- [Make `size_of`, `size_of_val`, and `align_of` terminates instead of ghost](https://github.com/creusot-rs/creusot/pull/1812)
- [Fix bugs in `BodyLocals::from_body`](https://github.com/creusot-rs/creusot/pull/1810)
- [Remove useless type parameter in `MapInv`](https://github.com/creusot-rs/creusot/pull/1811)
- [termination of `PermCell` methods](https://github.com/creusot-rs/creusot/pull/1800)
- [Better error message for incorrect usage of `dead`](https://github.com/creusot-rs/creusot/pull/1799)
- [Make private fields opaque](https://github.com/creusot-rs/creusot/pull/1795)
- [Fix spec of `Vec::clone`](https://github.com/creusot-rs/creusot/pull/1794)
- [Normalize result type of `#[erasure]` functions](https://github.com/creusot-rs/creusot/pull/1792)
- [erasure: ignore ghost `mut` bindings](https://github.com/creusot-rs/creusot/pull/1786)
- [Change erasure to consider `*const` and `*mut` as distinct](https://github.com/creusot-rs/creusot/pull/1784)
- [Ignore Fake borrows](https://github.com/creusot-rs/creusot/pull/1781)
- [erasure: Extend support for casts](https://github.com/creusot-rs/creusot/pull/1780)
- [Error on incorrect attributes](https://github.com/creusot-rs/creusot/pull/1771)
- [Better errors in `ghost!`](https://github.com/creusot-rs/creusot/pull/1742)
- [Fix detection of extern functions](https://github.com/creusot-rs/creusot/pull/1778)
- [Don't clone THIR bodies in `before_analysis`](https://github.com/creusot-rs/creusot/pull/1775)
- [Small fix in ghost macro](https://github.com/creusot-rs/creusot/pull/1768)
- [Simplify `inline_pearlite_subst` logic which does no longer need to support captures](https://github.com/creusot-rs/creusot/pull/1767)
- [erasure enhancements](https://github.com/creusot-rs/creusot/pull/1766)
- [Enable `check(ghost)` even for trusted functions](https://github.com/creusot-rs/creusot/pull/1763)
- [Fix erasure of trait methods](https://github.com/creusot-rs/creusot/pull/1755)
- [impl `Resolve` for `Seq`, `FMap`, `FSet`](https://github.com/creusot-rs/creusot/pull/1753)
- [Fix handling of absolute paths in cargo creusot prove](https://github.com/creusot-rs/creusot/pull/1751)
- [When determining resolution points, do not consider shared borrows to freeze the borrowee](https://github.com/creusot-rs/creusot/pull/1749)
- [Refactor handling of ensures/requires clauses in the pearlite parser, pretyper and in the front-end](https://github.com/creusot-rs/creusot/pull/1748)
- [`snapshot!` macro: do not call `Snapshot::new`](https://github.com/creusot-rs/creusot/pull/1747)
- [Make `addr_logic` a builtin](https://github.com/creusot-rs/creusot/pull/1744)
- [Open the body of `metadata_matches`](https://github.com/creusot-rs/creusot/pull/1740)

## [0.6.0] - 2025-09-29

### Highlights

- [Variants](https://github.com/creusot-rs/creusot/pull/1622) allow proving the termination of recursive functions and loops, which can then be used in ghost code. [Documentation.](https://doc.creusot.rs/creusot_std/macros/attr.variant.html)
  - `#[variant(...)]` annotations can be put on loops and recursive functions (either `#[logic]`, or program functions with `#[check(terminates)]` or `#[check(ghost)]`) with a quantity that must decrease at each iteration.
  - The type of a variant must implement the `logic::WellFounded` trait.
- [Erasure](https://github.com/creusot-rs/creusot/pull/1725) (+ [#1732](https://github.com/creusot-rs/creusot/pull/1732), [#1737](https://github.com/creusot-rs/creusot/pull/1737)) bridges the gap between code that is verified with Creusot (with specifications and ghost code made visible) and the code that is compiled (where specifications and ghost code are erased). [Documentation.](https://guide.creusot.rs/erasure.html)

#### Ghost code

- [Resource algebras](https://github.com/creusot-rs/creusot/pull/1542)
- [Local invariants](https://github.com/creusot-rs/creusot/pull/1599)
- [Ghost let](https://github.com/creusot-rs/creusot/pull/1682)
- [Add axiomatization of `Cell` with predicates (`PredCell`)](https://github.com/creusot-rs/creusot/pull/1673)

#### Support for Rust features

- Add support for const generics ([#1665](https://github.com/creusot-rs/creusot/pull/1665), [#1680](https://github.com/creusot-rs/creusot/pull/1680), [#1664](https://github.com/creusot-rs/creusot/pull/1664), [#1690](https://github.com/creusot-rs/creusot/pull/1690))
- Add support for pointer-to-pointer casts ([#1560](https://github.com/creusot-rs/creusot/pull/1560), [#1564](https://github.com/creusot-rs/creusot/pull/1564), [#1569](https://github.com/creusot-rs/creusot/pull/1569), [#1579](https://github.com/creusot-rs/creusot/pull/1579))
- Add minimal support for `dyn` to avoid crashing when encountering `#[derive(Debug)]` ([#1704](https://github.com/creusot-rs/creusot/pull/1704), [#1705](https://github.com/creusot-rs/creusot/pull/1705))
- [Translate `size_of`](https://github.com/creusot-rs/creusot/pull/1558)
- [Handle two-phase borrows](https://github.com/creusot-rs/creusot/pull/1529)
- [Support `?` operator](https://github.com/creusot-rs/creusot/pull/1491)
- [Generate `false` invariant for empty enums](https://github.com/creusot-rs/creusot/pull/1489)

#### `creusot prove`

New option `--ide-always` to open the Why3 IDE. And you can now select files to prove with short patterns like just the name of a module,
instead of full paths.

- [Improve `prove` options to open `why3 ide`](https://github.com/creusot-rs/creusot/pull/1521)
- [prove: Select Why3find targets by patterns](https://github.com/creusot-rs/creusot/pull/1625)
- [prove: Allow absolute paths to coma files](https://github.com/creusot-rs/creusot/pull/1678)
- [prove: Add `--no-cache` option](https://github.com/creusot-rs/creusot/pull/1615)

### Changes

- [Merge syntax into `#[logic]`](https://github.com/creusot-rs/creusot/pull/1655).
    + New `#[logic]` attribute arguments: `#[logic(law)]` (replaces `#[law]`), `#[logic(open)]` (replaces `#[open]`),
      `#[logic(opaque)]`, `#[logic(inline)]`.
    + `#[opaque]`
    + `#[creusot::item]`, `#[builtin]`, `#[intrinsic]`, for Creusot primitives
- `#[terminates]`, `#[pure]` are replaced by `#[check(terminates)]` and `#[check(ghost)]` ([#1652](https://github.com/creusot-rs/creusot/pull/1652))
- `#[predicates]` is subsumed by `#[logic]` ([#1594](https://github.com/creusot-rs/creusot/pull/1594))
- [Reorganize `creusot_contracts`](https://github.com/creusot-rs/creusot/pull/1714)
- [Rename `PCell` to `PermCell`](https://github.com/creusot-rs/creusot/pull/1720)

### Other features

#### Pearlite

- [Add support for "or patterns" in Pearlite](https://github.com/creusot-rs/creusot/pull/1628)
- [Add `seq!` macro in Pearlite](https://github.com/creusot-rs/creusot/pull/1541)
- [pearlite: Parse char literals](https://github.com/creusot-rs/creusot/pull/1483)
- [Forbid empty matches and casts from `!` in logic](https://github.com/creusot-rs/creusot/pull/1490)
- [Rework handling of unsized variables in Pearlite](https://github.com/creusot-rs/creusot/pull/1675)
- [Quantifiers and logic closures can have unsized params](https://github.com/creusot-rs/creusot/pull/1634)

#### Bitwise operations

- [Improve handling of shifts in logic](https://github.com/creusot-rs/creusot/pull/1626)
- [Shifts in logic](https://github.com/creusot-rs/creusot/pull/1577)
- [Add `nth_bit`](https://github.com/creusot-rs/creusot/pull/1613)

#### Misc

- [Lint for usage of `#[trusted]`](https://github.com/creusot-rs/creusot/pull/1639)
- [Add `creusot::why3_meta` attribute](https://github.com/creusot-rs/creusot/pull/1711)
- [Allow any calls to `FnDef` types, even if they are not constant (these are singleton types anyway)](https://github.com/creusot-rs/creusot/pull/1633)
- [Refactor generation `Fn`/`FnMut`/`FnOnce` specifications of closures and closure-like objects](https://github.com/creusot-rs/creusot/pull/1531)
- [Access pointer metadata in logic](https://github.com/creusot-rs/creusot/pull/1731)

#### `creusot-contracts`

- [Add specs for unchecked arithmetic](https://github.com/creusot-rs/creusot/pull/1568)
- [Add `PartialOrd` for `Int`](https://github.com/creusot-rs/creusot/pull/1557)
- [Fix and add some extern specs for strings](https://github.com/creusot-rs/creusot/pull/1484)
- [Access pointer metadata in logic](https://github.com/creusot-rs/creusot/pull/1731)

#### `creusot doc`

- [Prettier creusot-contracts API docs](https://github.com/creusot-rs/creusot/pull/1693)
- [Improve highlighting of contracts in documentation](https://github.com/creusot-rs/creusot/pull/1703)

### Toolchain

- [Update toolchain to nightly-2025-09-04](https://github.com/creusot-rs/creusot/pull/1659)
- [Update why3find to 1.2.0](https://github.com/creusot-rs/creusot/pull/1702)
- [Update to the latest Why3 version](https://github.com/creusot-rs/creusot/pull/1640)

## [0.5.0] - 2025-04-23

### Tooling

`cargo creusot new` and `cargo creusot init` can now also update existing Rust package manifests (`Cargo.toml`)
to enable verification with Creusot.

Improved error messages when `creusot-contracts` has the wrong version or is missing as a dependency.

- [Refactor handling of existing Rust projects](https://github.com/creusot-rs/creusot/pull/1471)
- [Handle version mismatch of `creusot-contracts`](https://github.com/creusot-rs/creusot/pull/1470)
- [`cargo creusot new`: Set specific version of `creusot-contracts`](https://github.com/creusot-rs/creusot/pull/1433)
- [Detect when `creusot-contracts` is not loaded](https://github.com/creusot-rs/creusot/pull/1404)

### Improved surface syntax

- **[Add basic support for RPIT](https://github.com/creusot-rs/creusot/pull/1351)**
- [Soundly erase `ghost!`](https://github.com/creusot-rs/creusot/pull/1458)
- [Write snapshots in `ghost!`](https://github.com/creusot-rs/creusot/pull/1450)
- [Infer the `FnMut` spec of a `Fn` closure](https://github.com/creusot-rs/creusot/pull/1444)
- [Do not validate purity of trusted program functions](https://github.com/creusot-rs/creusot/pull/1428)

### Improved Coma generation

- [Improve binder hygiene](https://github.com/creusot-rs/creusot/pull/1465)
- [In generated coma file, move all the use declarations to the beginning of modules, and remove duplicates](https://github.com/creusot-rs/creusot/pull/1419)
- [Fix spans in blocks, assertions, and extern specs](https://github.com/creusot-rs/creusot/pull/1408)
- [No need for additional unit parameter to functions](https://github.com/creusot-rs/creusot/pull/1417)

### Standard library (`creusot-contracts`)

- [Add Peano integers](https://github.com/creusot-rs/creusot/pull/1451)
- [Give a body to almost every extern spec in `option.rs`](https://github.com/creusot-rs/creusot/pull/1442)
- [Rename `GhostBox` to `Ghost`](https://github.com/creusot-rs/creusot/pull/1430)
- [Specify `std::hint::*`, `std::mem::drop` and `std::mem::forget`](https://github.com/creusot-rs/creusot/pull/1425)
- [Add difference operation in `fset`](https://github.com/creusot-rs/creusot/pull/1420)
- [Unsafe operations in `ptr_own`](https://github.com/creusot-rs/creusot/pull/1416)
- [Fix the spec of `Seq::get_mut_ghost`](https://github.com/creusot-rs/creusot/pull/1402)

## [0.4.0] - 2025-03-03

### Main features

#### Bitwise mode

The new `#[bitwise_proof]` attribute makes Creusot interpret machine integers as bit vectors instead of bounded integers,
giving meaning to bitwise operations.
Bitwise operators have an abstract specification when this attribute is not on.

Along with this feature, Pearlite is also extended with:

- arithmetic operations on machine integers, with a wrapping semantics;
- casts (`n as usize`).

Thanks to Laurent Schneider @laurentder.

#### Closure inference

Contracts for closures can now be omitted, to be inferred through Coma's novel `extspec` mechanism.

#### Prove with Why3find

The new command `cargo creusot prove` launches Why3find to automatically
generate proofs. This removes the need for manually editing sessions through
the Why3 IDE. The Why3 IDE remains useful to debug incomplete proofs,
via `cargo creusot prove -i`.

This more automated solution prevents the use of manual transformations,
such as `exists` to instantiate existential quantifiers.
This may require restructuring code to be more proof-friendly.
There are known challenges of that sort surrounding the specification
of iterators in `creusot-contracts`.

#### Documentation

- The [Creusot tutorial](https://guide.creusot.rs/tutorial.html) is an introduction to verify Rust programs with Creusot.
- The `creusot-contracts` API documentation is [available online](https://doc.creusot.rs/creusot_std/). It contains information about Creusot's attributes and macros (supplementing the [guide](https://guide.creusot.rs/)), and lists available functions and methods along with their contracts, including logic functions (which would be omitted by a simple `cargo doc`).

### Other improvements

#### Installation

The new `./INSTALL` script handles installing Creusot and tools (Why3, Why3find, and SMT solvers). It assumes that `cargo` and `opam` are installed.
In particular, `./INSTALL` creates an Opam switch dedicated to Creusot to ensure Why3 and Why3find remain available at their expected versions.

Just run `./INSTALL`.

#### Setting up new projects

The `cargo creusot new` and `cargo creusot init` generate the boilerplate to
get you started with a new verified Rust project.

#### Build with stable Rust compiler

Rust code containing Creusot contracts can now be compiled with a stable Rust compiler.
This is made possible by the following changes:

- make `creusot-contracts` buildable with a stable Rust compiler;
- hide `#[invariant(...)]` attributes, whose parsing requires the unstable features `proc_macro_hygiene` and `stmt_expr_attributes`.

#### Coma

Type translations are inlined in modules that use them. With this change, every Rust function is translated to a standalone module.

Improved metadata on goals: source spans are more accurate and labels are more informative (ensures, requires, and invariants are numbered).

The `prelude` (the Coma library imported by Creusot-translated artifacts) has been renamed to `creusot`.

### Standard library (`creusot-contracts`)

- Add extern specs for `get_unchecked` and `get_unchecked_mut` (slice methods) (#1382).
- Add `Mapping::index_logic` (you can write `f[x]`) and `such_that` (#1296).
- Implement `Clone` on `Seq`, `FMap`, `FSet` (#1289).
- Add `FMap::index_logic` (#1254).
- Rename `Seq::{push,pop}` to `{push_back,pop_back}`, add `{push_front,pop_front}` (#1224).
- Add `std::cmp` and `Ord` functions (#1305).
- Add specs for `HashSet`, `FSet`, and some iterators (ranges, `filter_map`, `rev`) (#1313).
- Implement `View`, `DeepModel`, and `Default` for `char` (#1381).

#### Iterators

- Add `Iterator` impls for `[T;N]` and `&mut I` (#1290).
- Add specs for iterators of `HashMap` and `HashSet` (#1306).
- Remove redundant `inv` in iterator specs (#1291).

#### Ghosts

- Add `PCell`: interior mutability with ghost ownership (#1262).
- Enable logic data structures to be used in ghost code (#1073).
- Add `Int` literals for ghost code, e.g, `1int` (#1256).
- Allow arithmetic operators on `Int` in ghost code (#1281).
- Add specs for raw pointers and ghost ownership for pointers (#1169).
- Add `FMap::split_mut_ghost` (#1356).
- Fix spec of `FMap::get_mut_ghost` (#1253).
- Strengthen `PtrOwn::disjoint_lemma` (#1295).

## [0.3.0] - 2024-10-27

### Cargo Creusot

Documentation using `cargo creusot doc` now includes functions specifications and logic function bodies (Diane Golfouse @dianegolfouse).

Proof obligations are now generated in a separate `verif` directory, and by default `cargo creusot` will generate one coma file per module in your program, this can enable faster iteration by only loading relevant submodules during verification.
The old behavior can be restored by passing the `--monolithic` flag.

Note: We are planning on removing the `--focus-on` option with the arrival of modular code generation.

The `cargo creusot why3 ide` has been made aware of this behavior.

### Creusot IDE

Not strictly speaking part of this release, we have recently published a new [Creusot IDE](https://github.com/creusot-rs/creusot-ide) extension on the VSCode Marketplace.
The extension currently provides syntax highlighting for Creusot, and dynamically updates the proof status within VSCode.

It also has support for running `why3find` on proofs that have pending obligations by interacting with an icon in the sidebar.


### Pearlite

Several minor but still important changes were made to Pearlite in this release, their descriptions follow.

#### Nested Trusted

The semantics of `#[trusted]` were slightly altered, the attribute is now inherited, which means that placing it on a module marks all contained functions as trusted. (Xavier Denis @xldenis, request by Molly MacLaren @mojeanmac)

#### Type invariants & Resolution

Type invariants were completely overhauled, several unsoundnesses were resolved in the process.
Invariants are now added as pre and post conditions to program functions, but are not enforced for logical constructs.

Logical functions and quantifiers no longer provide the invariant, meaning that you must explicitly guard them if you require the invariant to be upheld for a type.  This enables future support for empty types.

The resolution trait no longer uses specialization (meaning you no longer have to add `min_specialization` to your projects). Users should also now use the new, bare `resolve` functions if needed.
Resolution also comes with a proof obligation to demonstrate the soundness of user-provided implementations of the `Resolve` trait.

#### Syntax changes & bug fixes

New syntax to specify triggers in quantifiers (David Ewert @dewert99). Triggers can be added to quantifiers in the following way: `forall<x : T, .. > #![trigger exp1,..,expN] exp`.
Multi-triggers are supported by providing multiple comma separated values.

Fixes to `#[derive(DeepModel)]` for structs (Diane Golfouse @dianegolfouse).


#### Creusot standard library

The API support for `VecDeque` was extended, adding indexing, and a custom `Resolve` implementation. (David Ewert @dewert99)

New specifications for `map` and `filter` were added. While proven, the specification for `filter` is currently hard to successfully apply in projects, we expect revisions in future releases.

Several changes were made to the `GhostPtrMap` module. (@dewert99)

The `ShallowModel` trait was renamed to `View` which is hoped to be less confusing. (Armaël Guéneau @armael)

### Creusot Backend

#### Place-oriented reasoning

This release marks the complete transition of Creusot to a fully "place oriented" mode of reasoning.
For users, what this means, is generally an easier time working with type invariants, specifically with partially initialized structures and the closing of several lingering unsoundnesses.

#### Closures

Several crashes with regards to closures (especially nested) were fixed.
Support was added for `proof_assert!` inside of closures.

#### Structural Resolution

A new intrinsic `structural_resolve` generates a resolution statement from the conjunction of fields of a type. All user-defined implementations must be *weaker* than this.

#### Ownership in Ghost code

An initial, experimental version of ownership in ghost code was added, reintroducing the `ghost!` macro. Future releases will flesh out support in this area. (@dianegolfouse)

#### Coma

A major unsoundness in our encoding of pattern matching in Coma was solved. We found that this was exploited by solvers in a single test of our suite (though without affecting the end reuslt of the proof).
The issue was resolved.

Identifiers generated in Coma are now stable, meaning that re-organizing Rust code should not lead to any changes in generated proofs. This should improve the obsolecence of proofs in Why3. (Li-yao Xia @Lysxia)

### SMT Solvers

The Alt-Ergo solver was upgraded to version 2.6.0. As a bonus, it is now installed by `cargo creusot setup` itself instead of `opam`. (Armaël Guéneau @armael)

## [0.2.0] - 30/07/2024

### Cargo Creusot

Cargo creusot saw several minor improvements especially with regards to configurations.

Users upgrading from `v0.1` will need to regenerate their configuration by running `cargo creusot setup install`.

### Pearlite

This release introduces the foundations of termination checking in Creusot by providing two new macros: `#[terminates]` and `#[pure]`.

- `#[terminates]` indicates that a function terminates, these functions are allowed to crash or run out of memory.
- `#[pure]` these functions are *total*, they must terminate and cannot exhibit *any* side-effects.

The termination check generated by Creusot is currently overly conservative and does not support loops or mutally recursive functions.
We expect to lift this restriction in future releases.

While `terminates` functions may call either `pure` or `terminates` functions, `pure` can only call other `pure` functions.

### Creusot Backend

This change should mostly not be user-visible, but we want to disclose it both to encourage users to bring up any problems they encounter when moving to 0.2 and to share our vision for future releases.

Version 0.2 marks the transition of Creusot to the new intermediate verification language [Coma](https://coma-ivl.codeberg.page/quickstart.html). Coma is designed as a modern kernal language for the Why3 platform and offers incredible flexibility while keeping an extermely minimal core. This replaces our usage of MLCFG in Creusot as the language we target.

Using Coma we have a solution for the specification of closures which could allow us to elide significant portions of specifications in proofs.
We don't currently leverage this, but expect it to be ready by version 0.3.

We expect the primary noticable change to be a regression in the labels for proof tasks in logical functions, if you notice any other regressions including newly failing proofs, please report them on github.


### Why3find support

The code generated by Creusot was changed to be drop-in compatible with [`why3find`](https://git.frama-c.com/pub/why3find), an alternative cli-driven frontend for why3.
You can run `why3find prove creusot_generated_file.coma`, so long as the directory this is run in contains a copy of the `prelude` folder of Creusot.
Future verisons will integrate this natively into `cargo creusot`.

## [0.1.1]

This release contains a major bug fix for `cargo creusot` fixing the loading of metadata for crates such as `creusot-contracts`. If your proofs were not passing before, this may be why.

It also bumps the associated version of why3 to 1.7.2 from 1.7.1




The following are the release notes for the first official version of Creusot, a verification tool for safe Rust programs. Using Creusot you can prove -- formally -- that your Rust program behaves in a specific manner.

Creusot allows you to annotate your code using *contracts* which describe correctness conditions for your program. Creusot then uses SMT solvers to check that these contracts hold for all possible runs of the program. All of this is done statically without running your program, and contracts are erased at compilation time.

Creusot is currently best suited for the verification of code like data-structures or algorithm implementations, and less so for systems which interact heavily with the outside world or exploit concurrency. Notable projects using Creusot include the [CreuSAT](https://github.com/sarsko/creusat) verified SAT solver and the [Sprout](https://github.com/xldenis/cdsat) SMT solver.

Since this is the first release of Creusot, we will cover the currently implemented features and aspects of Rust which are supported.

*Creusot is still very experimental software, you should expect some obscure crashes and missing features.*

## Getting Started with Creusot

To get started as a user with Creusot, we recommend checking out the [README](https://github.com/creusot-rs/creusot/blob/master/README.md).

## Cargo Integration

Creusot provides the `cargo creusot` binary which serves to make verification of crates simple.
To get started with Creusot, you can run `cargo creusot` on your crate, generating proof obligations in `target/your-crate.mlcfg`.
These proof obligations can be discharged using Why3 and the Why3 IDE.

### `cargo creusot setup`

To help you manage your Creusot and Why3 installations, we provide `cargo creusot setup`.
Through this command you can install, or view the Creusot specific Why3 configuration and prover installations.

```
Setup and manage Creusot's installation

Usage: creusot setup <COMMAND>

Commands:
  status   Show the current status of the Creusot installation
  install  Setup Creusot or update an existing installation
  help     Print this message or the help of the given subcommand(s)

Options:
  -h, --help  Print help
```

`cargo creusot setup install` can currently download and install binaries for `CVC4`, `CVC5` and `Z3`. Eventually it will also be capable of installing `Alt-Ergo` and `Why3` for you (currently these need to be installed separately using opam). See the README for detailed installation instructions.

'External' versions of supported provers can be provided via the `--external` flag.

## Supported Language Features

Creusot supports a large portion of the Rust language, some of these language constructs are listed below:

### Basic Language constructs

**Control flow:** All control flow syntax is supported:`while`, `loop`, `for`, `if`, `else`, `let if`, `let else`, `break`, `continue`, etc..

**Borrows** Creusot has complete support for all forms of borrowing in Rust. **This includes mutable borrows**. You can create borrows, reborrow fields, store borrows in types, **all operations on borrows are supported**.

### Traits

**Traits Decls & Impls:** Curently, we support traits with associated methods types, and constants. We also handle implementations of these traits.
GATs are currently unsupported.

**Bounds:** We support trait bounds involving associated types.
Bounds involving GATs, const generics, or HRTB are unsupported.

**Trait Objects**: Trait objects are not supported.

### Closures

Creusot supports most closures in Rust, including `FnOnce`, `FnMut` or `Fn`, and we also support `move` closures. Async closures are not supported as Creusot does not support `async` code currently.

### Iterators

By building off our support for closures and traits, we provide extensive support for iterators and iterator chains in Creusot.

## Unsupported Language Features

Equally important are the parts of Rust which are unsupported by Creusot, if your code uses these you will need to rewrite it before Creusot can help you verify your code.

### Async

Async code is currently unsupported by Creusot, we do not support generators or coroutines in our encoding.

### Unsafe

Creusot's verification relies on the Rust type system's ownership so we cannot verify code using raw pointers.
When raw pointers are encountered, Creusot will not crash but instead generate verification conditions which will be unprovable for almost anything.
This allows trivial usage of mutable pointers for things like `vec![]`.

### Trait Objects

We do not currently support trait object reasoning. Like with raw pointers we generate verification conditions which are useless for anything beyond the most trivial checks.
This allows usage of `println!()` or similar macros to work.

### HRTB & GATs

Advanced features like Higher-Ranked Trait Bounds or Generic Associated Types are not currently supported by Creusot.

## Specification Language: Pearlite

To enable verification, Creusot provides a *specification language* called Pearlite which you can use to annotate your code with assertions code must satisfy. Pearlite includes many features that are targeted to make specific kinds of Rust code verifiable, which we will list below.

### Contracts & Assertions

Pearlite provides several forms of contracts you can use to specify your code:

- `#[requires(..)]` specifies a precondition for a function. This accepts a Pearlite expression as argument. Requires clauses will be checked at all program function call sites.
- `#[ensures(..)` specifies a postcondition for a function. Accepts a Pearlite expression. Creusot will check that all function exits uphold the postcondition.
- `#[variant(..)]` specifies a *variant* which can be used to show that a function terminates. A variant clause must evaluate to a type with a strictly decreasing, finite size (aka a well-founded order in math speak). Examples of this are positive integers, or any Rust type defined with `Box`. This will be enforced at all recursive calls.
- `#[invariant(..)]` specifies a *loop invariant*, a property which is true throughout every iteration of a loop. Invariants are the only thing Creusot uses to reason about the behavior of loops. This is checked at loop entry and at the end of each loop iteration.
- `proof_assert!(..)` is a Pearlite analogue to Rust's `assert!` macro. It allows you to assert the truth value of a Pearlite expression, which may mention ghost code.
- `#[trusted]` tells Creusot not to generate any proof obligations for the attached function.
### Pearlite Expressions

Pearlite is a *total*, *functional* language with a syntax similar to Rust. It extends the syntax of Rust expressions in several minor ways, and more importantly has different *semantics*, implied by its totality.
This means that operations like `a + b` are always defined, even for values which would panic in ordinary Rust. Instead, in Pearlite they would produce an *unspecified value*.

#### Basic Syntax

Pearlite syntax corresponds of basic Rust expressions: variables, literals, let bindings, if-else, match, function calls & type constructors, extended with a few new operations.
We provide quantifiers `forall<x : T, ..> expr` and `exists<x : T, .. > expr` for univeral and existential quantification respectively.
We also have the postfix "model" operator `@` which is a sugar for Creusot's `ShallowModel` trait.
The most important operation in Pearlite is the `^` final operator which is used to dereference a mutable borrow at the end of its lifetime.

Pearlite can be written in two different ways, either as ordinary Rust, in which case you are restricted to the Rust syntax fragment of Pearlite, or using the `pearlite!{}` macro which provides our additional syntax:

```
#[predicate]
fn my_function(x: Int) -> bool {
    x >= 0 // can use basic pearlite here
}

#[predicate]
fn exists_inverse(y : Int) -> bool {
 pearlite! { exists< x : Int> x + y == 0 }
}
```

Pearlite contract clauses are implicitly wrapped in a `pearlite!` macro invocation.

#### Mutable Borrows

Rust code uses lots of mutable borrows, so having an efficient method for reasoning about them and proving code using borrows is important.
Pearlite provides the `^` final value operator which mirrors `*` by dereferencing in the "future" of a borrow.

Using this we could specify a simple increment function as follows:

```rust
#[requires(x < 1000u32)]
#[ensures(^ x == *x + 1u32)]
fn incr(x : &mut u32) { *x += 1}
```
This postcondition can be read as "the final value of x is its initial value + 1".

Where the `^` final value becomes particularly handy is when functions return mutable borrows, like the following:

```rust
#[ensures(^ result == (^x).0)]
#[ensures(* result == (* x).0)]
fn project(x: &mut (u32, bool)) -> &mut u32 {
    &mut x.0
}
```

By adding this postcondition stating that the final value of the result is the same as the final value of the first field of `x`, Creusot can track updates to the `x` through the returned borrow.

This kind of code which mirrors a specification for the current and final values is so common that we also provide "logical (re) borrowing" as a syntactic sugar. The prior example could instead be written as:

```rust
#[ensures(result == &mut x.0)]
fn project(x: &mut (u32, bool)) -> &mut u32 {
    &mut x.0
}
```

### Logical Types

In verification, we often want to use abstractions which have nicer mathematical properties than real-world types and values (like unbounded integers, mathematical sets, etc...).
Several of these types are provided as part of the Pearlite standard library:
- `Int` the type of mathematical integers. You can convert a machine integer to an `Int` by taking its model `x@`.
- `Seq<T>` the type of sequences, useful for reasoning about arrays and vectors
- `FSet<T>` the type of *finite* sets.
- `Map<A, B>` the type of mappings from `A` to `B` (aka, functions between `A` and `B`).

### Predicates and Logical functions

Users can define their own Pearlite functions and predicates through the `#[logic]` and `#[predicate]` attributes.
When these attributes are attached to a function, they will be interpreted as Pearlite definitions and available in contracts but not in programs.

Logical functions and predicates can be given contracts, and will then generate proof obligations to make sure those contracts hold.
However, it is well defined to call a logical function even with values that do not satisfy its precondition: the output will then be an (unspeficied) value which does not uphold the postcondition.

Several modifiers can be applied to Pearlite functions:

- `#[open(path)]` specifies the *opacity* of a definition, an important concept which controls which proofs can see the body of a definition and which see only a symbol.
- `prophetic`, `#[predicate]` and `#[logic]` can accept a `prophetic` argument `#[predicate(prophetic)]` which enables access to the final operator `^`.

### Ghost code

Pearlite currently supports a basic form of ghost code known as *snapshots*. Using the `snapshot!` macro you can take a "copy" of a Rust value at a given point in time to use in your proofs. This can be useful to reason about the evolution of state in loops like the following sort routine:

```rust
  let old_v = snapshot! { v };
    let mut i = 0;
    #[invariant(sorted_range(v@, 0, i@))]
    #[invariant(v@.permutation_of(old_v@))]
    while i < v.len() {
        if i == 0 || v[i - 1] <= v[i] {
            i += 1;
        } else {
            v.swap(i - 1, i);
            i -= 1;
        }
    }
```

We use the snapshot before the loop to ensure that we are only permutting elements which were originally in our array, not adding or removing them.

### Trait laws & Refinements

Trait declarations can include logical functions and predicates, along with contracts on their program functions.
Each implementation of the trait will then have to prove that they are at least as precise as the contract, their preconditions must be no more strict and their postcondition cannot be weaker than the trait signature itself.

Often, there are certain properties which are useful for reasoning about types which implement a given trait, like how `Ord` describes a *total order* and should be transitive, anti-symmetric and reflexive.
These kinds of properties are called "laws" and can be enforced by adding a trait item marked with the `#[law]` attribute and appropriate contract.
Creusot will automatically consider all possible laws when generating proof obligations, alleviating the user from having to remind the tool about these properties.

### Closure Contracts

When working with closures, contracts gain a few additional powers.
First, contracts of closures can mention the captured variables. These will have the same type as the Rust variable, that is, if a closure captures `x: T` by mutable borrow, the contract will still see `x` as having type `T` not `&mut T`.
Additionally, in postconditions we can use the `old(..)` function to refer to the value of a capture *before* the call. `old(..)` can only be applied to captured variables of a closure.

Note, the contracts of a closure are not allowed to capture additional variables.

### Type Invariants

Certain types have additional "validity" properties beyond what is allowed by their constructors.
These properties can be enforced by implementing the `Invariant` trait provided by Creusot.
This trait declares a type as having a "type invariant" which must be enforced defined points: when a value is being passed to a function, when a value is being returned, and when a value a borrowed value ends its lifetime.
Creusot will automatically instrument your code with the relevant invariant checks for types which implement this trait.

### Extern Specs

Because verified Rust code must inevitably interact with the unverified outside world, we provide the `extern_spec!` macro which allows you to assume that outside functions satisfy a contract.

The macro accepts a set of Rust modules describing the path of the functions being specified:

```rust
extern_spec! {
    mod std {
        mod mem {
            #[ensures(^dest == src)]
            #[ensures(result == *dest)]
            fn replace<T>(dest: &mut T, src: T) -> T;
        }
    }
}
```

Calls to externally specified functions will have their contracts enforced.

Extern specs are also allowed to refine trait bounds: this is useful for when you need a generic function to only accept "well behaved" types, like in the following:

```rust=
extern_spec! {
    mod std {
        mod cmp {
            trait PartialEq<Rhs> {
                #[ensures(result == (self.deep_model() == rhs.deep_model()))]
                fn eq(&self, rhs: &Rhs) -> bool
                where
                    Self: DeepModel,
                    Rhs: DeepModel<DeepModelTy = Self::DeepModelTy>;
            }
        }
    }
}
```

We require that the types of `eq`'s parameter implement the Creusot specific `DeepModel` trait, allowing us to use `deep_model` in its specification.

When an extern spec has refined trait bounds, Creusot will enforce that all trait implementations and function calls respect these bounds.

### `creusot-contracts`

Pearlite is provided as part of the `creusot-contracts` crate which ships with a set of `extern_specs!` for parts of the Rust standard library and various useful logical functions, types and traits.

Some of the specified types & traits are:
- `Vec`
- `Deque`
- `[T]`
- `std::mem`
- `Box`
- `Range`
- `Clone`, `Copy`, `PartialEq`, `PartialOrd`
- `FromIterator` and `IntoIterator`
- `Iterator`:  We provide support for the following adapters
    - `skip`
    - `take`
    - `repeat`, `cycle`, `empty`, `once`, `collect`
    - `enumerate`
    - `cloned`, `copied`
    - `fuse`
    - `zip`
    - `map` (via `map_inv`)
    - Implementations of iterator for core types like `Vec`, `[T]`, `[T; N]`, `0..n` are supported.

We also provide logical types like `Int`, `Map`, `FSet`, `Set`, `Seq`, along with useful apis for each of those types.

## Conclusion

Thanks for your interest in Creusot, we hope it will be of use to you!

There are many small contributions and features which have gone unlisted, but we hope to have described the essential ones.
Going forward, we'd like to make more frequent releases, avoiding the issue of having a giant release every 3 years.

I'd like to thank some of the contributors that have made Creusot possible, this list is not exhaustive:
- Yusuke Matsushita (@shiatsumat)
- Sarek Skotam (@sarsko)
- Jacques-Henri Jourdan (@jhjourdan)
- Dominik Stolz (@voidc)
- David Ewert (@dewert99)
- Diane Golfouse (@dianegolfouse)
- Armaël Guéneau (@armael)

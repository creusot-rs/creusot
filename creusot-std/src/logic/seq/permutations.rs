use creusot_std::{logic, logic::Set, prelude::*};

/// injectivity, surjectivity and theorems
impl Seq<Int> {
    /// This predicate is true if and only if `self` is injective
    /// and contains only elements in the integral range `m..n`.
    #[logic(open)]
    pub fn inj_in_range(self, m: Int, n: Int) -> bool {
        pearlite! {
            (forall<i> 0 <= i && i < self.len() ==> m <= self[i] && self[i] < n) && self.injective()
        }
    }

    /// This predicate is true if and only if `self` contains every
    /// integer in the range `m..n`.
    #[logic(open)]
    pub fn surj_on_range(self, m: Int, n: Int) -> bool {
        pearlite! {
            forall<j> m <= j && j < n ==> self.contains(j)
        }
    }

    #[logic(open)]
    pub fn bij_with_range(self, m: Int, n: Int) -> bool {
        self.inj_in_range(m, n) && self.surj_on_range(m, n)
    }

    /// A sequence that is injective into `m..n` has length at most `n - m`.
    #[logic(opaque)]
    #[requires(self.inj_in_range(m, n))]
    #[requires(m <= n)]
    #[ensures(self.len() <= n - m)]
    pub fn inj_in_range_len(self, m: Int, n: Int) {
        inj_aux(self, m, n, self.len());
    }

    /// A sequence that is surjective onto `m..n` has length at least `n - m`.
    #[logic(opaque)]
    #[requires(self.surj_on_range(m, n))]
    #[ensures(self.len() >= n - m)]
    pub fn surj_on_range_len(self, m: Int, n: Int) {
        if m <= n {
            surj_aux(self, m, n);
        }
    }

    /// A sequence that is bijective with `m..n` has length exactly `n - m`.
    #[logic(opaque)]
    #[requires(self.bij_with_range(m, n))]
    #[requires(m <= n)]
    #[ensures(self.len() == n - m)]
    pub fn bij_with_range_len(self, m: Int, n: Int) {
        self.inj_in_range_len(m, n);
        self.surj_on_range_len(m, n);
    }

    /// An surjection onto `m..n` of length at most `n - m` is a permutation of `m..n`.
    #[logic(opaque)]
    #[requires(self.surj_on_range(m, n))]
    #[requires(self.len() <= n - m)]
    #[ensures(self.bij_with_range(m, n))]
    #[ensures(self.len() == n - m)]
    pub fn surj_on_range_len_bij(self, m: Int, n: Int) {
        pearlite! {
            surj_aux(self, m, n);
            Set::from_predicate(|i| m <= self[i] && self[i] < n).count_in_range_full(m, n);
            proof_assert!(forall<i> 0 <= i && i < self.len() ==> m <= self[i] && self[i] < n);

            match logic::try_such_that(|(i1, i2)|
                0 <= i1 && i1 <= i2 && i2 < self.len() && self[i1] == self[i2] && i1 != i2
            ) {
                None => {
                    self.inj_in_range_len(m, n);
                }
                Some((i1, _i2)) => {
                    surj_aux_ne(self, m, n, self[i1]);
                    let ne_set = Set::from_predicate(|i| self[i] != self[i1]);
                    proof_assert!(ne_set.count_in_range(0, self.len()) >= n - m - 1);
                    let eq_set = Set::from_predicate(|i| self[i] == self[i1]);
                    eq_set.count_in_range_two(0, self.len());
                    proof_assert!(eq_set.count_in_range(0, self.len()) >= 2);
                    let full_set = Set::from_predicate(|_| true);
                    full_set.count_in_range_full(0, self.len());
                    proof_assert!(full_set.count_in_range(0, self.len()) == n - m);
                    ne_set.count_in_range_add(eq_set, full_set, 0, self.len());
                }
            }
        }
    }

    /// An injection into `0..n` of length at least `n` is a permutation of `0..n`.
    #[logic(opaque)]
    #[requires(self.inj_in_range(m, n))]
    #[requires(self.len() >= n - m)]
    #[requires(m <= n)]
    #[ensures(self.bij_with_range(m, n))]
    #[ensures(self.len() == n - m)]
    pub fn inj_in_range_len_bij(self, m: Int, n: Int) {
        pearlite! {
            inj_aux(self, m, n, self.len());
            proof_assert!(n - m == self.len());
            let set = Set::from_predicate(|j| self.contains(j));
            proof_assert!(set.count_in_range(m, n) == n - m);
            set.count_in_range_full(m, n);
            inj_helper(self, m, n);
        }
    }
}

//private lemmas
#[logic(opaque)]
#[requires(a <= j)]
#[requires(s.surj_on_range(a, j))]
#[ensures(Set::from_predicate(|i| a <= s[i] && s[i] < j).count_in_range(0, s.len()) >= j - a)]
#[variant(j - a)]
fn surj_aux(s: Seq<Int>, a: Int, j: Int) {
    if a < j {
        surj_aux(s, a, j - 1);
        proof_assert!(s.contains(j - 1));
        let idx_set = Set::from_predicate(|i| s[i] == j - 1);
        idx_set.count_in_range_empty(0, s.len());
        proof_assert!(idx_set.count_in_range(0, s.len()) >= 1);
        idx_set.count_in_range_add(
            Set::from_predicate(|i| a <= s[i] && s[i] < j - 1),
            Set::from_predicate(|i| a <= s[i] && s[i] < j),
            0,
            s.len(),
        );
    }
}

#[logic(opaque)]
#[requires(forall<i> 0 <= i && i < s.len() ==> m <= s[i] && s[i] < n)] // necessary for the disjoint union (count_in_range_add) but could be relaxed
#[requires(s.surj_on_range(m, n))]
#[requires(m <= k && k < n)]
#[ensures(Set::from_predicate(|i| s[i] != k).count_in_range(0, s.len()) >= n - m - 1)]
fn surj_aux_ne(s: Seq<Int>, m: Int, n: Int, k: Int) {
    surj_aux(s, m, k);
    surj_aux(s, k + 1, n);
    let below = Set::from_predicate(|i| m <= s[i] && s[i] < k);
    let above = Set::from_predicate(|i| k + 1 <= s[i] && s[i] < n);
    below.count_in_range_add(above, Set::from_predicate(|i| s[i] != k), 0, s.len());
}

#[logic(opaque)]
#[requires(m <= n)]
#[requires(s.inj_in_range(m, n))]
#[requires(0 <= k && k <= s.len())]
#[ensures(k == Set::from_predicate(|j| exists<i> 0 <= i && i < k && s[i] == j).count_in_range(m, n))]
#[variant(k)]
fn inj_aux(s: Seq<Int>, m: Int, n: Int, k: Int) {
    pearlite! {
        if k > 0 {
            let new_set = Set::from_predicate(|j| exists<i> i == k - 1 && s[i] == j);
            new_set.count_in_range_empty(m, n);
            new_set.count_in_range_two(m, n);
            proof_assert!(new_set.count_in_range(m, n) == 1);
            inj_aux(s, m, n, k - 1);
            Set::from_predicate(|j| exists<i> 0 <= i && i < k - 1 && s[i] == j).count_in_range_add(
                new_set, Set::from_predicate(|j| exists<i> 0 <= i && i < k && s[i] == j), m, n,
            );
        }
    }
}

#[logic(opaque)]
#[requires(forall<j> m <= j && j < n ==> (|k| exists<i> 0 <= i && i < s.len() && s[i] == k)[j])]
#[ensures(s.surj_on_range(m, n))]
fn inj_helper(s: Seq<Int>, m: Int, n: Int) {}

/// `permutation_of` and theorems
impl<T> Seq<T> {
    /// true if and only if `other` is a permutation of `self`, which is
    /// defined as having the same length and the same element counts.
    /// This definition makes it trivially an equivalence relation.
    #[logic(open)]
    #[ensures(forall<i, j> self.exchange(other, i, j) ==> result)]
    pub fn permutation_of(self, other: Self) -> bool {
        |i| {
            |j| {
                if self.exchange(other, i, j) {
                    permutation_of_exchange(self, other, i, j);
                }
            }
        };
        pearlite! {
            self.len() == other.len() &&
            forall<t> self.count(0, self.len(), t) == other.count(0, other.len(), t)
        }
    }

    /// Bijectively reindexing a sequence yields a permutation.
    #[logic(opaque)]
    #[requires(idx.len() == other.len())]
    #[requires(idx.bij_with_range(0, self.len()))]
    #[requires(forall<i> 0 <= i && i < idx.len() ==> other[i] == self[idx[i]])]
    #[ensures(self.permutation_of(other))]
    pub fn permutation_of_reindex(self, other: Seq<T>, idx: Seq<Int>) {
        pearlite! {
            idx.bij_with_range_len(0, self.len());
            |t: T| {
                permutation_of_reindex_aux(self, other, idx, t, idx.len());
                Set::from_predicate(|j| self[j] == t && idx.contains(j))
                    .count_in_range_congr(Set::from_predicate(|j| self[j] == t), 0, self.len());
                proof_assert!(self.count(0, self.len(), t) == other.count(0, other.len(), t));
            };
        }
    }

    /// A permutation can always be seen as a bijective reindexing.
    #[logic(opaque)]
    #[requires(self.permutation_of(other))]
    #[ensures(result.len() == other.len())]
    #[ensures(result.bij_with_range(0, self.len()))]
    #[ensures(forall<i> 0 <= i && i < result.len() ==> other[i] == self[result[i]])]
    pub fn reindex_of_permutation(self, other: Seq<T>) -> Seq<Int> {
        let res = Seq::create(other.len(), |i| {
            if 0 <= i && i < other.len() {
                extract_indices(self, other[i], self.len())[get_indices_in_class(other)[i]]
            } else {
                0
            }
        });
        proof_assert!(res.inj_in_range(0, self.len()));
        res.inj_in_range_len_bij(0, self.len());
        res
    }
}

#[logic(opaque)]
#[requires(s1.exchange(s2, i, j))]
#[ensures(s1.len() == s2.len())]
#[ensures(forall<t> s1.count(0, s1.len(), t) == s2.count(0, s2.len(), t))]
pub fn permutation_of_exchange<T>(s1: Seq<T>, s2: Seq<T>, i: Int, j: Int) {
    |t: T| {
        if i < j {
            s1.count_right(0, i, t);
            s1.count_join(0, i + 1, j, t);
            s1.count_right(0, j, t);
            s1.count_join(0, j + 1, s1.len(), t);
            s1.count_congr(s2, 0, i, t);
            s1.count_congr(s2, i + 1, j, t);
            s1.count_congr(s2, j + 1, s1.len(), t);
            proof_assert!(s1.count(0, s1.len(), t) == s2.count(0, s2.len(), t));
        } else if j < i {
            s1.count_right(0, j, t);
            s1.count_join(0, j + 1, i, t);
            s1.count_right(0, i, t);
            s1.count_join(0, i + 1, s1.len(), t);
            s1.count_congr(s2, 0, j, t);
            s1.count_congr(s2, j + 1, i, t);
            s1.count_congr(s2, i + 1, s1.len(), t);
            proof_assert!(s1.count(0, s1.len(), t) == s2.count(0, s2.len(), t));
        } else {
            s1.count_right(0, i, t);
            s1.count_join(0, i + 1, s1.len(), t);
            s1.count_congr(s2, 0, i, t);
            s1.count_congr(s2, i + 1, s1.len(), t);
            proof_assert!(s1.count(0, s1.len(), t) == s2.count(0, s2.len(), t));
        }
    };
}

//private lemmas
#[logic(opaque)]
#[requires(idx.len() == s2.len())]
#[requires(idx.inj_in_range(0, s1.len()))]
#[requires(forall<i> 0 <= i && i < idx.len() ==> s2[i] == s1[idx[i]])]
#[requires(0 <= k && k <= idx.len())]
#[ensures(s2.count(0, k, t) ==
    Set::from_predicate(|j| s1[j] == t && exists<i> 0 <= i && i < k && idx[i] == j)
    .count_in_range(0, s1.len())
)]
#[variant(k)]
fn permutation_of_reindex_aux<T>(s1: Seq<T>, s2: Seq<T>, idx: Seq<Int>, t: T, k: Int) {
    pearlite! {
        if k > 0 {
            permutation_of_reindex_aux(s1, s2, idx, t, k - 1);
            let new_set = Set::from_predicate(|j| s1[j] == t && idx[k - 1] == j);
            new_set.count_in_range_add(
                Set::from_predicate(|j| s1[j] == t && exists<i> 0 <= i && i < k - 1 && idx[i] == j),
                Set::from_predicate(|j| s1[j] == t && exists<i> 0 <= i && i < k && idx[i] == j),
                0, s1.len(),
            );
            new_set.count_in_range_empty(0, s1.len());
            if s2[k - 1] == t {
                new_set.count_in_range_two(0, s1.len());
                proof_assert!(new_set.count_in_range(0, s1.len()) == 1);
            } else {
                proof_assert!(new_set.count_in_range(0, s1.len()) == 0);
            }
            s2.count_right(0, k - 1, t);
        } else {
            Set::from_predicate(|j| s1[j] == t && exists<i> 0 <= i && i < k && idx[i] == j)
                .count_in_range_empty(0, s1.len());
        }
    }
}

#[logic(opaque)]
#[requires(0 <= i && i <= s.len())]
#[ensures(forall<j> 0 <= j && j < result.len() ==> 0 <= result[j] && result[j] < i && s[result[j]] == t)]
#[ensures(result.len() == s.count(0, i, t))]
#[ensures(forall<j, k> 0 <= j && j < k && k < result.len() ==> result[j] < result[k])]
#[variant(i)]
fn extract_indices<T>(s: Seq<T>, t: T, i: Int) -> Seq<Int> {
    if i == 0 {
        seq![]
    } else {
        let prev = extract_indices(s, t, i - 1);
        s.count_right(0, i - 1, t);
        if s[i - 1] == t { prev.snoc(i - 1) } else { prev }
    }
}

#[logic(opaque)]
#[ensures(result.len() == s.len())]
#[ensures(forall<j> 0 <= j && j < result.len() ==> 0 <= result[j] && result[j] < s.count(0, s.len(), s[j]))]
#[ensures(forall<j, k> 0 <= j && j < k && k < result.len() ==> s[j] == s[k] ==> result[j] < result[k])]
fn get_indices_in_class<T>(s: Seq<T>) -> Seq<Int> {
    |i| {
        |j| {
            if 0 <= i && i < j && j <= s.len() {
                s.count_right(0, i, s[i]);
                s.count_join(0, i + 1, j, s[i]);
                proof_assert!(s.count(0, i, s[i]) < s.count(0, j, s[i]));
            }
        }
    };
    Seq::create(s.len(), |i| if 0 <= i { s.count(0, i, s[i]) } else { 0 })
}

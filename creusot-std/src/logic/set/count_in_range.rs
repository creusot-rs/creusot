use super::Set;
use creusot_std::prelude::*;

impl Set<Int> {
    /// Counts the number of integers `i` in the range `a..b` such
    /// that `self.contains(i)`.
    #[logic]
    #[requires(a <= b)]
    #[ensures(0 <= result && result <= b - a)]
    #[variant(b - a)]
    pub fn count_in_range(self, a: Int, b: Int) -> Int {
        if a >= b {
            0
        } else {
            self.count_in_range(a, b - 1) + if self.contains(b - 1) { 1 } else { 0 }
        }
    }

    /// This is added for completeness, mostly useless because of the postcondition
    /// of `count_in_range`    
    #[logic(opaque)]
    #[ensures(self.count_in_range(a, a) == 0)]
    pub fn count_in_range_base(self, a: Int) {}

    #[logic(opaque)]
    #[requires(a <= b)]
    #[ensures(self.count_in_range(a - 1, b) == self.count_in_range(a, b) + if self.contains(a - 1) { 1 } else { 0 })]
    #[variant(b - a)]
    pub fn count_in_range_left(self, a: Int, b: Int) {
        if a < b {
            self.count_in_range_left(a, b - 1);
        }
    }

    #[logic(opaque)]
    #[requires(a <= b)]
    #[ensures(self.count_in_range(a, b + 1) == self.count_in_range(a, b) + if self.contains(b) { 1 } else { 0 })]
    pub fn count_in_range_right(self, a: Int, b: Int) {}

    /// Congruence lemma for `count_in_range`. If two sets are equivalent
    /// on the range that is considered, the counts are equal.
    #[logic(opaque)]
    #[requires(a <= b)]
    #[requires(forall<i> a <= i && i < b ==> self.contains(i) == other.contains(i))]
    #[ensures(self.count_in_range(a, b) == other.count_in_range(a, b))]
    #[variant(b - a)]
    pub fn count_in_range_congr(self, other: Self, a: Int, b: Int) {
        if a < b {
            self.count_in_range_congr(other, a, b - 1);
        }
    }

    /// The count is zero if an only if the set is empty on the whole range.
    /// The conclusion may also be useful in the following form:
    /// `(self.count_in_range(a, b) > 0) == (exists<i> a <= i && i < b && self.contains(i))`.
    #[logic(opaque)]
    #[requires(a <= b)]
    #[ensures((self.count_in_range(a, b) == 0) == (forall<i> a <= i && i < b ==> !self.contains(i)))]
    #[variant(b - a)]
    pub fn count_in_range_empty(self, a: Int, b: Int) {
        if a < b {
            self.count_in_range_empty(a, b - 1);
        }
    }

    /// The count is `b - a` if and only if the set contains the whole range.
    /// The conclusion may also be useful in the following form:
    /// `(self.count_in_range(a, b) < b - a) == (exists<i> a <= i && i < b && !self.contains(i))`.
    #[logic(opaque)]
    #[requires(a <= b)]
    #[ensures((self.count_in_range(a, b) == b - a) == (forall<i> a <= i && i < b ==> self.contains(i)))]
    #[variant(b - a)]
    pub fn count_in_range_full(self, a: Int, b: Int) {
        if a < b {
            self.count_in_range_full(a, b - 1);
        }
    }

    /// The count is at least `2` if and only if the set contains at least two integers in the range.
    /// The conclusion may also be useful in the following form:
    /// `(self.count_in_range(a, b) <= 1) ==
    ///  (forall<i, j> a <= i && i <= j && j < b ==> self.contains(i) && self.contains(j) ==> i == j)`.
    #[logic(opaque)]
    #[requires(a <= b)]
    #[ensures(
        (self.count_in_range(a, b) >= 2) ==
        (exists<i, j> a <= i && i < j && j < b && self.contains(i) && self.contains(j))
    )]
    #[variant(b - a)]
    pub fn count_in_range_two(self, a: Int, b: Int) {
        if a < b {
            if self.contains(b - 1) {
                self.count_in_range_empty(a, b - 1);
            } else {
                self.count_in_range_two(a, b - 1);
            }
        }
    }

    /// The count of two disjoint subsets is equal to the sum of the two counts.
    #[logic(opaque)]
    #[requires(a <= b)]
    #[requires(forall<i> a <= i && i < b ==> !(self.contains(i) && other.contains(i)))]
    #[requires(forall<i> a <= i && i < b ==> union.contains(i) == (self.contains(i) || other.contains(i)))]
    #[ensures(union.count_in_range(a, b) == self.count_in_range(a, b) + other.count_in_range(a, b))]
    #[variant(b - a)]
    pub fn count_in_range_add(self, other: Self, union: Self, a: Int, b: Int) {
        if a < b {
            self.count_in_range_add(other, union, a, b - 1);
        }
    }

    /// Chasles's relation for `count_in_range`.
    #[logic(opaque)]
    #[requires(a <= b && b <= c)]
    #[ensures(self.count_in_range(a, c) == self.count_in_range(a, b) + self.count_in_range(b, c))]
    #[variant(c - b)]
    pub fn count_in_range_join(self, a: Int, b: Int, c: Int) {
        if b < c {
            self.count_in_range_join(a, b, c - 1);
        }
    }
}

extern crate creusot_std;
use creusot_std::prelude::*;

pub enum Tree {
    Node(Box<Tree>, u32, Box<Tree>),
    Leaf,
}
use Tree::*;

#[trusted]
fn random() -> bool {
    panic!()
}

impl Tree {
    #[logic(open)]
    pub fn sum(self) -> Int {
        pearlite! {
            match self {
                Node(tl, a, tr) => tl.sum() + a@ + tr.sum(),
                Leaf => 0,
            }
        }
    }

    #[logic(opaque)]
    #[ensures(self.sum() >= 0)]
    fn lemma_sum_nonneg(&self) {
        match self {
            Node(tl, _, tr) => {
                tl.lemma_sum_nonneg();
                tr.lemma_sum_nonneg();
            }
            Leaf => (),
        }
    }

    #[requires(self.sum() <= 1_000_000)]
    #[ensures(result@ == self.sum())]
    fn sum_x(&self) -> u32 {
        match self {
            Node(tl, a, tr) => {
                snapshot! { tl.lemma_sum_nonneg() };
                snapshot! { tr.lemma_sum_nonneg() };
                tl.sum_x() + *a + tr.sum_x()
            }
            Leaf => 0,
        }
    }

    #[ensures((^self).sum() - self.sum() == (^result)@ - result@)]
    #[ensures(result@ <= self.sum())]
    fn take_some(&mut self) -> &mut u32 {
        match self {
            Node(mtl, ma, mtr) => {
                snapshot! { mtl.lemma_sum_nonneg() };
                snapshot! { mtr.lemma_sum_nonneg() };
                if random() {
                    ma
                } else if random() {
                    mtl.take_some()
                } else {
                    mtr.take_some()
                }
            }
            Leaf => loop {},
        }
    }
}

#[requires(t.sum() + k@ <= 1_000_000)]
pub fn inc_some_tree(mut t: Tree, k: u32) {
    let sum0 = t.sum_x();
    let ma = t.take_some();
    *ma += k;
    assert!(t.sum_x() == sum0 + k);
}

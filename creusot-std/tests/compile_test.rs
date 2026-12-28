// Test that we can build verified code without enabling unstable features

use creusot_std::prelude::*;

// Test that `ensures` removes loop invariants
#[ensures(true)]
pub fn f() {
    #[invariant(true)]
    for _ in 0..1 {
        #[creusot_std::invariant(true)]
        while false {
            #[::creusot_std::invariant(true)]
            loop {}
        }
    }
}

// Test that the derive macros of logic traits generate impls without Creusot
#[allow(dead_code)]
mod derives {
    use creusot_std::prelude::*;

    #[derive(DeepModel)]
    #[DeepModelTy(derive(PartialOrdLogic, OrdLogic))]
    pub struct Struct<T, U: Copy> {
        pub x: u32,
        y: Option<T>,
        pub(crate) z: U,
    }

    #[derive(DeepModel)]
    #[DeepModelTy(derive(PartialOrdLogic))]
    #[DeepModelTy(derive(OrdLogic))]
    pub(super) enum Enum<T: Copy> {
        A,
        B(T, bool),
        C { c: Struct<u32, T> },
    }

    #[derive(DeepModel)]
    struct Unit;

    #[derive(DeepModel)]
    enum List {
        Nil,
        Cons(u32, Box<List>),
    }

    #[derive(PartialOrdLogic, OrdLogic)]
    #[DeepModelTy_bounds]
    pub struct Model<T: DeepModel>(pub T::DeepModelTy, pub Int);

    #[derive(DeepModel)]
    #[DeepModelTy = "Model"]
    pub struct ExternalModel<T>(pub T, pub u32);

    // The name of the generated type is hidden
    pub struct UnitDeepModel;

    fn deep_model<T: DeepModel>() {}
    fn ord<T: DeepModel<DeepModelTy: OrdLogic>>() {}
    fn same_model<T: DeepModel<DeepModelTy = U>, U>() {}

    #[test]
    fn test() {
        ord::<Struct<u32, bool>>();
        ord::<Enum<u32>>();
        ord::<ExternalModel<u32>>();
        same_model::<ExternalModel<u32>, Model<u32>>();
        deep_model::<Unit>();
        deep_model::<List>();
    }
}

#[test]
fn objective() {
    fn objective<T: creusot_std::ghost::Objective + ?Sized>() {}
    objective::<Vec<u32>>();
    objective::<str>();
}

// Specifications of the basic operations of `std::collections::HashMap`.
extern crate creusot_std;
use creusot_std::prelude::*;
use std::collections::HashMap;

pub fn new_insert_index() {
    let mut map: HashMap<u32, u32> = HashMap::new();
    proof_assert!(map@.is_empty());
    let absent = map.contains_key(&1);
    proof_assert!(!absent);

    let previous = map.insert(1, 10);
    proof_assert!(previous == None);
    let present = map.contains_key(&1);
    proof_assert!(present);
    let value = map[&1];
    proof_assert!(value == 10u32);

    let previous = map.insert(1, 20);
    proof_assert!(previous == Some(10u32));
    let value = map[&1];
    proof_assert!(value == 20u32);
    let other = map.contains_key(&2);
    proof_assert!(!other);
}

// The key is looked up in a borrowed form: `str` instead of `String`.
#[ensures(result == map@.lookup(key@))]
pub fn borrowed_key(map: &HashMap<String, u32>, key: &str) -> Option<u32> {
    if map.contains_key(key) { Some(map[key]) } else { None }
}

//@ [!lean] skip
//@ [lean] subdir=VecInsert
#![feature(register_tool)]
#![register_tool(verify)]
//! Tests for the model of `Vec::insert`.
//! <https://doc.rust-lang.org/std/vec/struct.Vec.html#method.insert>

pub fn insert_at<T>(v: &mut Vec<T>, index: usize, element: T) {
    v.insert(index, element);
}

/// The first insertion in the Rust documentation example.
pub fn insert_middle() -> Vec<char> {
    let mut v = Vec::from(['a', 'b', 'c']);
    v.insert(1, 'd');
    v
}

/// The second insertion in the example appends to the result of the first.
pub fn insert_end() -> Vec<char> {
    let mut v = insert_middle();
    v.insert(4, 'e');
    v
}

pub fn insert_empty() -> Vec<u8> {
    let mut v = Vec::new();
    v.insert(0, 7);
    v
}

#[verify::test]
pub fn test_insert_example() {
    let v = insert_middle();
    assert!(v.len() == 4);
    assert!(v[0] == 'a' && v[1] == 'd' && v[2] == 'b' && v[3] == 'c');
    let v = insert_end();
    assert!(v.len() == 5);
    assert!(v[0] == 'a' && v[1] == 'd' && v[2] == 'b' && v[3] == 'c' && v[4] == 'e');
}

#[verify::test]
pub fn test_insert_empty() {
    let mut v = insert_empty();
    assert!(v.len() == 1 && v[0] == 7);
    insert_at(&mut v, 0, 8);
    assert!(v.len() == 2 && v[0] == 8 && v[1] == 7);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn insert_example() {
        test_insert_example();
    }

    #[test]
    fn insert_empty_and_front() {
        test_insert_empty();
    }

    #[test]
    #[should_panic(expected = "insertion index")]
    fn one_past_end_panics() {
        let mut v = vec![7];
        let index = v.len() + 1;
        insert_at(&mut v, index, 8);
    }

    #[test]
    fn usize_max_length_panics() {
        // Zero-sized elements let us exercise the element count without a huge allocation.
        let mut v = Vec::from([(); usize::MAX - 1]);
        insert_at(&mut v, usize::MAX - 1, ());
        assert_eq!(v.len(), usize::MAX);
        assert!(std::panic::catch_unwind(move || insert_at(&mut v, usize::MAX, ())).is_err());
    }
}

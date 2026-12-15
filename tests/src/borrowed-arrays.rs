//@ [!lean] skip
//@ [lean] subdir=BorrowedArrays
//@ [lean] aeneas-args=-lean-bounded

pub fn array() -> &'static [u8; 3] {
    b"get"
}

pub fn repeated() -> &'static [u8] {
    b"000"
}

pub fn empty() -> &'static [u8; 0] {
    b""
}

#[cfg(test)]
mod tests {
    #[test]
    fn borrows_outlive_the_call() {
        assert_eq!(super::array(), &[103, 101, 116]);
        assert_eq!(super::repeated(), &[48, 48, 48]);
        assert_eq!(super::empty(), &[]);
    }
}

//@ [!lean] skip
//@ [lean] subdir=Bounded
//@ [lean] aeneas-args=-lean-bounded

pub fn checked(input: Result<u8, u8>, extra: u8) -> Result<u8, u8> {
    match input {
        Ok(v) => Ok(v + extra),
        Err(reason) => Err(reason),
    }
}

pub fn increment(target: &mut u8, extra: u8) -> u8 {
    let old = *target;
    *target += extra;
    old
}

// In a bind with no expected type, `¬ flag` would infer Prop rather than
// Bool, making the two arms of the match disagree.
pub fn default_flag(bytes: Option<&[u8]>, fallback: bool) -> bool {
    let present = match bytes {
        Some(b) => !b.is_empty(),
        None => fallback,
    };
    present && fallback
}

pub fn combine(flags: &[u8]) -> bool {
    let mut seen = false;
    for &flag in flags {
        if flag == 2 {
            return false;
        }
        if flag == 1 {
            seen = true;
        }
    }
    seen
}

pub fn widen(flag: bool) -> (i8, u64, u64) {
    (flag as i8, flag as u64, u64::MAX - flag as u64)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn answers() {
        assert_eq!(widen(false), (0, 0, 18446744073709551615));
        assert_eq!(widen(true), (1, 1, 18446744073709551614));
        assert_eq!(checked(Ok(2), 3), Ok(5));
        assert_eq!(checked(Err(8), 255), Err(8));
        let mut target = 10;
        assert_eq!(increment(&mut target, 12), 10);
        assert_eq!(target, 22);
        assert!(!combine(&[]));
        assert!(combine(&[1, 0]));
        assert!(!combine(&[1, 0, 2]));
        assert!(!combine(&[2, 0, 1]));
    }

    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "attempt to add with overflow")]
    fn overflowing_sum() {
        let _ = checked(Ok(1), u8::MAX);
    }
}

//@ [!lean] skip
//@ [lean] subdir=LoopExits
//@ [lean] aeneas-args=-lean-bounded

// An early return from a loop in only one arm must skip the continuation
// shared with the other arm. The other arm must still execute it exactly once.
pub fn checked_sum(run: bool, values: &[u8], extra: u8) -> Result<u8, u8> {
    let mut sum = 0u8;
    if run {
        for &v in values {
            if v == 0 {
                return Err(sum);
            }
            sum += v;
        }
    }
    Ok(sum + extra)
}

pub fn first_nonzero(row: Option<&[u8]>, fallback: u8) -> Option<u8> {
    if let Some(row) = row {
        for &v in row {
            if v != 0 {
                return Some(v);
            }
        }
    }
    // A return inside the continuation must also leave the loop.
    if fallback == 0 {
        return None;
    }
    Some(fallback)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn continuation() {
        assert_eq!(checked_sum(false, &[1, 0], 3), Ok(3));
        assert_eq!(checked_sum(true, &[], 3), Ok(3));
        assert_eq!(checked_sum(true, &[1, 2], 3), Ok(6));
        assert_eq!(checked_sum(true, &[1, 0, 2], 255), Err(1));
        assert_eq!(first_nonzero(None, 6), Some(6));
        assert_eq!(first_nonzero(Some(&[0]), 0), None);
        assert_eq!(first_nonzero(Some(&[0, 5]), 6), Some(5));
    }
}

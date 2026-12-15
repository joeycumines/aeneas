//@ [!lean] skip
//@ [lean] subdir=BoundedSlices
//@ [lean] aeneas-args=-lean-bounded

pub fn take(input: &[u8], count: usize) -> Result<(&[u8], &[u8]), usize> {
    if count > input.len() {
        return Err(count);
    }
    Ok(input.split_at(count))
}

pub fn suffix(input: &[u8], count: usize) -> Result<Vec<u8>, usize> {
    let (_, rest) = take(input, count)?;
    Ok(rest.to_vec())
}

fn item_width(input: &[u8]) -> Result<usize, usize> {
    let (item, _) = take(input, input[0] as usize + 1)?;
    Ok(item.len())
}

pub fn lengths(input: &[u8]) -> Result<usize, usize> {
    let mut total = 0;
    while total < input.len() {
        let (_, remaining) = input.split_at(total);
        total += item_width(remaining)?;
    }
    Ok(total)
}

pub fn replace(rows: &mut [Vec<u8>], i: usize, j: usize, value: u8) -> u8 {
    let slot = &mut rows[i][j];
    let previous = *slot;
    *slot = value;
    previous
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn boundaries() {
        assert_eq!(take(&[1, 2], 0), Ok((&[][..], &[1, 2][..])));
        assert_eq!(suffix(&[1, 2], 1), Ok(vec![2]));
        assert_eq!(suffix(&[1, 2], 2), Ok(vec![]));
        assert_eq!(suffix(&[1, 2], 3), Err(3));
        assert_eq!(lengths(&[1, 6, 0]), Ok(3));
        assert_eq!(lengths(&[0, 2, 6]), Err(3));
    }

    #[test]
    fn nested_update() {
        let mut rows = [vec![], vec![7, 8, 9]];
        assert_eq!(replace(&mut rows, 1, 1, 5), 8);
        assert_eq!(rows, [vec![], vec![7, 5, 9]]);
    }

    #[test]
    #[should_panic(expected = "index out of bounds")]
    fn end_of_inner_vector() {
        replace(&mut [vec![1]], 0, 1, 5);
    }

    #[test]
    #[should_panic(expected = "index out of bounds")]
    fn end_of_outer_slice() {
        replace(&mut [vec![1]], 1, 0, 5);
    }
}

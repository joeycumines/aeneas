//@ [!lean] skip
//@ [lean] subdir=LoopPrefix
//@ [lean] aeneas-args=-lean-bounded

pub fn cloned(input: &[Vec<u8>], limit: usize) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for v in input {
        if out.len() == limit {
            break;
        }
        out.push(v.clone());
    }
    out
}

pub fn copied(input: &[u8], limit: usize) -> Vec<u8> {
    let mut out = Vec::new();
    for v in input {
        if out.len() == limit {
            break;
        }
        out.push(*v);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prefix() {
        let xs = [vec![11], vec![12, 13]];
        assert_eq!(cloned(&xs, 0), Vec::<Vec<u8>>::new());
        assert_eq!(cloned(&xs, 1), &[vec![11]]);
        assert_eq!(cloned(&xs, 3), xs);
        assert_eq!(copied(&xs[1], 1), &[12]);
    }
}

//@ [!lean] skip
//@ [lean] subdir=BoundedStrings
//@ [lean] aeneas-args=-lean-bounded

#![no_std]
extern crate alloc;

use alloc::{string::String, vec::Vec};
use core::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Problem {
    Empty,
    Encoding,
}

impl fmt::Display for Problem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Empty => "empty",
            Self::Encoding => "invalid UTF-8",
        })
    }
}

impl core::error::Error for Problem {}

#[derive(Clone, PartialEq, Eq)]
pub struct Label(String);

impl core::str::FromStr for Label {
    type Err = Problem;

    fn from_str(s: &str) -> Result<Self, Problem> {
        if s.is_empty() {
            return Err(Problem::Empty);
        }
        Ok(Self(String::from(s)))
    }
}

impl Label {
    pub fn decode(bytes: Vec<u8>) -> Result<Self, Problem> {
        match String::from_utf8(bytes) {
            Ok(s) => {
                if s.is_empty() {
                    return Err(Problem::Empty);
                }
                Ok(Self(s))
            }
            Err(_) => Err(Problem::Encoding),
        }
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }

    pub fn bytes(&self) -> &[u8] {
        self.0.as_bytes()
    }

    pub fn into_bytes(self) -> Vec<u8> {
        self.0.into_bytes()
    }

    pub fn matches(&self, s: &str) -> bool {
        self.0 == s
    }

    pub fn join(s: &str, other: &str) -> Self {
        let mut text = String::new();
        text.push_str(s);
        text.push_str("/");
        text.push_str(other);
        Self(text)
    }
}

pub struct Frame<'a> {
    pub name: &'a str,
    pub body: &'a [u8],
}

pub fn check(frame: Frame<'_>, labels: &[Label]) -> Option<usize> {
    for label in labels {
        if label.as_str() == frame.name {
            return Some(frame.body.len());
        }
    }
    None
}

pub fn repeat(s: &str) -> Vec<String> {
    let mut strings = Vec::new();
    strings.push(String::from(s));
    strings.clone()
}

pub struct Labels(Vec<Label>);

impl Default for Labels {
    fn default() -> Self {
        Self(Vec::new())
    }
}

pub fn blank<T: Default>() -> T {
    T::default()
}

pub fn has_label(labels: &[Label], key: &Label) -> bool {
    labels.contains(key)
}

pub fn has_indices(rows: &[usize], tags: &[u32]) -> bool {
    rows.contains(&256) && tags.contains(&1)
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn strings() {
        assert!(blank::<Labels>().0.is_empty());
        let a = Label::join("a", "é");
        let labels = [a.clone()];
        assert!(has_label(&labels, &a));
        assert!(has_indices(&[0, 256], &[1]));
        assert!(!has_indices(&[256], &[]));
        assert!(a.matches("a/é"));
        assert_eq!(a.bytes(), &[97, 47, 195, 169]);
        assert!(Label::decode(a.into_bytes()) == Ok(labels[0].clone()));
        assert!(Label::decode(vec![240, 159, 146, 150]) == Ok(Label(String::from("💖"))));
        assert!(Label::decode(vec![0, 159, 146, 150]) == Err(Problem::Encoding));
        assert!(Label::decode(vec![237, 160, 128]) == Err(Problem::Encoding));
        assert!(Label::decode(vec![]) == Err(Problem::Empty));
        assert_eq!(repeat("a"), ["a"]);
        let frame = Frame {
            name: "a/é",
            body: b"test",
        };
        assert_eq!(check(frame, &labels), Some(4));
    }
}

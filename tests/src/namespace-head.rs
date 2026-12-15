//@ [!lean] skip

pub mod data {
    pub struct Item {
        pub value: u8,
    }

    pub fn value(item: &Item) -> u8 {
        item.value
    }
}

pub struct Pair {
    pub data: data::Item,
    pub other: data::Item,
}

pub fn select(data: &Pair, left: bool) -> u8 {
    if left {
        data::value(&data.data)
    } else {
        data::value(&data.other)
    }
}

//! The append-only exact-scale records compiled by build.rs.

use std::sync::LazyLock;

use super::{Entry, Group, Scale};
use crate::Dimension;

pub(super) static SYSTEM_ENTRIES: LazyLock<Vec<Entry>> = LazyLock::new(|| {
    let mut data: &'static [u8] = include_bytes!(concat!(env!("OUT_DIR"), "/systems.bin"));
    let mut entries = Vec::new();
    while !data.is_empty() {
        let length = take::<1>(&mut data)[0].into();
        let (name, rest) = data.split_at(length);
        data = rest;
        let dimension = take::<7>(&mut data).map(|byte| i32::from(i8::from_le_bytes([byte])));
        let numerator = i128::from_le_bytes(take(&mut data));
        let denominator = i128::from_le_bytes(take(&mut data));
        let offset_numerator = i128::from_le_bytes(take(&mut data));
        let offset_denominator = i128::from_le_bytes(take(&mut data));
        let pi = i8::from_le_bytes(take(&mut data));
        let group = match take::<1>(&mut data)[0] {
            0 => Group::Plain,
            1 => Group::Energy,
            _ => unreachable!("validated catalogue group"),
        };
        entries.push(Entry {
            name: std::str::from_utf8(name).expect("validated catalogue name"),
            dimension: Dimension::from_integers(dimension),
            radians: 0,
            steradians: 0,
            scale: if offset_numerator != 0 {
                Scale::Offset {
                    numerator,
                    denominator,
                    offset_numerator,
                    offset_denominator,
                }
            } else {
                Scale::Exact {
                    numerator,
                    denominator,
                    pi,
                }
            },
            prefixable: false,
            group,
        });
    }
    entries
});

fn take<const N: usize>(data: &mut &'static [u8]) -> [u8; N] {
    let (head, tail) = data
        .split_first_chunk::<N>()
        .expect("validated catalogue record");
    *data = tail;
    *head
}

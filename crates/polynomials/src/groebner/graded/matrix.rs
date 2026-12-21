//! Symbolic closure and sparse echelon steps for a homogeneous degree batch.

use std::collections::HashMap;

use crate::PolynomialError;

use super::{Field, plain};
use crate::groebner::coefficients::{Coefficients, Residues};
use crate::groebner::packed::Layout;
use crate::groebner::pairs::Pair;
use crate::groebner::reduction::{Divisors, Element};
use crate::groebner::sparse::{Sparse, quotient_into};

const MAX_COLUMNS: usize = 80_000;
const MAX_ENTRIES: usize = 2_000_000;
const MAX_BATCH: usize = 128;

type Row = Vec<(usize, u64)>;

/// Consume up to one batch of pairs at the current minimum degree.
pub(super) fn take_batch(pairs: &mut Vec<Pair>) -> Vec<Pair> {
    let degree = pairs
        .iter()
        .map(|pair| pair.lcm[0])
        .min()
        .expect("nonempty");
    let mut batch = Vec::new();
    pairs.retain(|p| {
        if p.lcm[0] == degree && batch.len() < MAX_BATCH {
            batch.push(p.clone());
            false
        } else {
            true
        }
    });
    batch
}

#[derive(Clone, Copy)]
struct Shifted {
    element: usize,
    shift: u64,
}

struct Support {
    index: HashMap<u64, usize>,
    columns: Vec<u64>,
    reducers: Vec<Shifted>,
    entries: usize,
}

impl Support {
    fn add(&mut self, row: &Shifted, keys: &[Vec<u64>]) {
        let keys = &keys[row.element];
        self.entries += keys.len();
        for &key in keys {
            let key = key + row.shift;
            self.index.entry(key).or_insert_with(|| {
                let index = self.columns.len();
                self.columns.push(key);
                index
            });
        }
    }

    fn too_large(&self) -> bool {
        self.entries > MAX_ENTRIES || self.columns.len() > MAX_COLUMNS
    }
}

pub(super) fn reduce_batch(
    ring: &Residues<'_>,
    layout: Layout,
    width: usize,
    divisors: &Divisors<'_, u64>,
    keys: &[Vec<u64>],
    pairs: &[Pair],
) -> Result<Option<Vec<Element<u64>>>, PolynomialError> {
    if !layout.degree_fits(pairs[0].lcm[0]) {
        return Ok(None);
    }
    let mut support = Support {
        index: HashMap::new(),
        columns: Vec::new(),
        reducers: Vec::new(),
        entries: 0,
    };
    let mut quotient = Vec::new();
    let mut decoded = vec![0; width];
    let shifted = |element: usize, target: &[u32], quotient: &mut Vec<u32>| {
        quotient_into(
            target,
            divisors.elements[element].polynomial.leading(),
            quotient,
        );
        Shifted {
            element,
            shift: layout.pack(quotient),
        }
    };
    let mut targets = Vec::with_capacity(pairs.len());
    for pair in pairs {
        let a = shifted(pair.first, &pair.lcm, &mut quotient);
        let b = shifted(pair.second, &pair.lcm, &mut quotient);
        support.add(&a, keys);
        support.add(&b, keys);
        if support.too_large() {
            return Ok(None);
        }
        targets.push((a, b));
    }
    // Close the set of columns under shifted old reducers. Each reducible
    // column gets exactly one reducer, whose tail has only smaller keys.
    let mut i = 0;
    while i < support.columns.len() {
        if i.is_multiple_of(256) {
            ring.run().check()?;
        }
        layout.unpack(support.columns[i], &mut decoded);
        if let Some(found) = divisors.find(ring, &decoded, 0, 0) {
            let row = shifted(divisors.list[found].element, &decoded, &mut quotient);
            support.add(&row, keys);
            if support.too_large() {
                return Ok(None);
            }
            support.reducers.push(row);
        }
        i += 1;
    }
    support.columns.sort_unstable_by(|a, b| b.cmp(a));
    for (index, &column) in support.columns.iter().enumerate() {
        *support.index.get_mut(&column).expect("known column") = index;
    }
    let columns = &support.index;
    let entries = |row: Shifted| {
        keys[row.element]
            .iter()
            .zip(&divisors.elements[row.element].polynomial.coefficients)
            .map(move |(&key, &value)| (columns[&(key + row.shift)], value))
    };
    let n = support.columns.len();
    let mut echelon: Vec<Option<Row>> = vec![None; n];
    for row in &support.reducers {
        let mut pivot = entries(*row);
        let (lead, one) = pivot.next().expect("nonzero reducer");
        debug_assert_eq!(one, 1);
        // Leave out the leading 1, which is used only to select the factor.
        echelon[lead] = Some(pivot.collect());
    }
    let field = Field::new(ring.modulus);
    let mut scratch = vec![0; n];
    let mut result = Vec::new();
    for (a, b) in &targets {
        ring.run().check()?;
        scratch.fill(0);
        for (index, value) in entries(*a) {
            scratch[index] = value;
        }
        for (index, value) in entries(*b) {
            scratch[index] += field.p - value;
        }
        let mut free = Vec::new();
        for index in 0..n {
            let value = field.reduce(scratch[index]);
            if value == 0 {
                continue;
            }
            if let Some(pivot) = &echelon[index] {
                let factor = field.p - value;
                for &(column, entry) in pivot {
                    let slot = &mut scratch[column];
                    // A product fits below 2^62; keep the accumulator
                    // below 2^63 without reducing it on every update.
                    *slot += entry * factor;
                    if *slot >= 1 << 63 {
                        *slot = field.reduce(*slot);
                    }
                }
            } else {
                free.push((index, value));
            }
        }
        if let Some(&(lead, value)) = free.first() {
            let inverse = ring
                .modulus
                .inverse(value)
                .ok_or(PolynomialError::NotInvertible)?;
            let mut polynomial = Sparse::with_capacity(width, free.len());
            for (column, value) in &mut free {
                *value = field.reduce(*value * inverse);
                layout.unpack(support.columns[*column], &mut decoded);
                polynomial.push(&decoded, *value);
            }
            echelon[lead] = Some(free.drain(1..).collect());
            result.push(plain(polynomial));
        }
    }
    Ok(Some(result))
}

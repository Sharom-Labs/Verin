//! Symbolic closure and sparse echelon steps for a homogeneous degree batch.

mod exact;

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

pub(super) fn prepare<R: Coefficients>(
    ring: &R,
    layout: Layout,
    width: usize,
    divisors: &Divisors<'_, R::Value>,
    keys: &[Vec<u64>],
    pairs: &[Pair],
) -> Result<Option<Plan>, PolynomialError> {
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
    let place = |row: Shifted| Placed {
        element: row.element,
        columns: keys[row.element]
            .iter()
            .map(|&key| support.index[&(key + row.shift)] as u32)
            .collect(),
    };
    let reducers = support.reducers.into_iter().map(place).collect();
    let targets = targets
        .into_iter()
        .map(|(a, b)| (place(a), place(b)))
        .collect();
    Ok(Some(Plan {
        columns: support.columns,
        reducers,
        targets,
        entries: support.entries,
    }))
}

struct Placed {
    element: usize,
    columns: Vec<u32>,
}

impl Placed {
    fn values<'a>(
        &'a self,
        elements: &'a [Element<u64>],
    ) -> impl Iterator<Item = (usize, u64)> + 'a {
        self.columns
            .iter()
            .zip(&elements[self.element].polynomial.coefficients)
            .map(|(&i, &c)| (i as usize, c))
    }
}

pub(super) struct Plan {
    columns: Vec<u64>,
    reducers: Vec<Placed>,
    targets: Vec<(Placed, Placed)>,
    pub(super) entries: usize,
}

enum Pivot<'a> {
    Old(&'a Placed),
    New(Row),
}

impl Plan {
    pub(super) fn keep_targets(&mut self, emitted: &[usize]) {
        let mut i = 0;
        let mut used = emitted.iter().copied().peekable();
        self.targets.retain(|_| {
            let retain = used.peek() == Some(&i);
            if retain {
                used.next();
            }
            i += 1;
            retain
        });
    }

    pub(super) fn reduce(
        &self,
        ring: &Residues<'_>,
        layout: Layout,
        width: usize,
        elements: &[Element<u64>],
        emitted: &mut Vec<usize>,
    ) -> Result<Vec<Element<u64>>, PolynomialError> {
        let n = self.columns.len();
        let mut echelon: Vec<Option<Pivot<'_>>> = (0..n).map(|_| None).collect();
        for row in &self.reducers {
            echelon[row.columns[0] as usize] = Some(Pivot::Old(row));
        }
        let field = Field::new(ring.modulus);
        let mut scratch = vec![0; n];
        let mut result = Vec::new();
        let mut decoded = vec![0; width];
        for (target, (a, b)) in self.targets.iter().enumerate() {
            ring.run().check()?;
            scratch.fill(0);
            for (index, value) in a.values(elements) {
                scratch[index] = value;
            }
            for (index, value) in b.values(elements) {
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
                    let mut update = |column: usize, entry: u64| {
                        let slot = &mut scratch[column];
                        *slot += entry * factor;
                        if *slot >= 1 << 63 {
                            *slot = field.reduce(*slot);
                        }
                    };
                    match pivot {
                        Pivot::Old(row) => {
                            for (c, v) in row.values(elements).skip(1) {
                                update(c, v);
                            }
                        }
                        Pivot::New(row) => {
                            for &(c, v) in row {
                                update(c, v);
                            }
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
                    layout.unpack(self.columns[*column], &mut decoded);
                    polynomial.push(&decoded, *value);
                }
                free.remove(0);
                echelon[lead] = Some(Pivot::New(free));
                result.push(plain(polynomial));
                emitted.push(target);
            }
        }
        Ok(result)
    }
}

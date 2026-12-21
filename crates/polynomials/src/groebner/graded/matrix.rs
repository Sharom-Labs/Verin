//! Symbolic closure and sparse echelon steps for a homogeneous degree batch.

mod exact;

use std::collections::HashMap;
use std::ops::Range;

use crate::PolynomialError;

use super::{Field, plain};
use crate::groebner::coefficients::{Coefficients, Residues};
use crate::groebner::packed::Layout;
use crate::groebner::pairs::Pair;
use crate::groebner::reduction::{Divisors, Element};
use crate::groebner::sparse::{Sparse, quotient_into};

// Working-set targets, not eligibility limits. A single pair is always
// allowed to finish under the caller's Run even if its closure is large.
const BATCH_COLUMNS: usize = 80_000;
const BATCH_ENTRIES: usize = 3_500_000;
const MAX_BATCH: usize = 256;

type Row = Vec<(u32, u32)>;

/// Consume up to one batch of pairs at the current minimum degree.
fn take_batch(pairs: &mut Vec<Pair>) -> Vec<Pair> {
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
        self.entries > BATCH_ENTRIES || self.columns.len() > BATCH_COLUMNS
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
    let split_allowed = pairs.len() > 1;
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
        if split_allowed && support.too_large() {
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
            if split_allowed && support.too_large() {
                return Ok(None);
            }
            support.reducers.push(row);
        }
        i += 1;
    }
    if u32::try_from(support.columns.len()).is_err() {
        return Ok(None);
    }
    support.columns.sort_unstable_by(|a, b| b.cmp(a));
    for (index, &column) in support.columns.iter().enumerate() {
        *support.index.get_mut(&column).expect("known column") = index;
    }
    // A contiguous slab replaces one allocation per shifted row. The
    // temporary hash table is dropped before numerical elimination.
    let mut positions = Vec::new();
    if positions.try_reserve_exact(support.entries).is_err() {
        return Ok(None);
    }
    let mut place = |row: Shifted| {
        let begin = positions.len();
        positions.extend(
            keys[row.element]
                .iter()
                .map(|&key| support.index[&(key + row.shift)] as u32),
        );
        Placed {
            element: row.element,
            positions: begin..positions.len(),
        }
    };
    let reducers = support.reducers.into_iter().map(&mut place).collect();
    let targets = targets
        .into_iter()
        .map(|(a, b)| (place(a), place(b)))
        .collect();
    Ok(Some(Plan {
        columns: support.columns,
        positions,
        reducers,
        targets,
        entries: support.entries,
    }))
}

/// Retry a large symbolic closure with fewer target pairs instead of
/// abandoning the modular image. Put the deferred pairs back before the
/// basis update so the ordinary pair criteria still see them.
pub(super) fn prepare_batch<R: Coefficients>(
    ring: &R,
    layout: Layout,
    width: usize,
    divisors: &Divisors<'_, R::Value>,
    keys: &[Vec<u64>],
    pairs: &mut Vec<Pair>,
) -> Result<(Vec<Pair>, Option<Plan>), PolynomialError> {
    let mut batch = take_batch(pairs);
    if !layout.degree_fits(batch[0].lcm[0]) {
        return Ok((batch, None));
    }
    loop {
        if let Some(plan) = prepare(ring, layout, width, divisors, keys, &batch)? {
            return Ok((batch, Some(plan)));
        }
        if batch.len() == 1 {
            // An indivisible closure cannot be represented by this kernel.
            return Ok((batch, None));
        }
        let half = batch.len() / 2;
        pairs.splice(..0, batch.drain(half..));
    }
}

struct Placed {
    element: usize,
    positions: Range<usize>,
}

impl Placed {
    fn values<'a>(
        &'a self,
        plan: &'a Plan,
        elements: &'a [Element<u64>],
    ) -> impl Iterator<Item = (usize, u64)> + 'a {
        plan.row(self)
            .iter()
            .zip(&elements[self.element].polynomial.coefficients)
            .map(|(&i, &c)| (i as usize, c))
    }
}

pub(super) struct Plan {
    columns: Vec<u64>,
    positions: Vec<u32>,
    reducers: Vec<Placed>,
    targets: Vec<(Placed, Placed)>,
    pub(super) entries: usize,
}

enum Pivot<'a> {
    Old(&'a Placed),
    New(Row),
}

impl Plan {
    fn row(&self, placed: &Placed) -> &[u32] {
        &self.positions[placed.positions.clone()]
    }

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
            echelon[self.row(row)[0] as usize] = Some(Pivot::Old(row));
        }
        let field = Field::new(ring.modulus);
        let mut scratch = vec![0; n];
        let mut result = Vec::new();
        let mut decoded = vec![0; width];
        let mut free = Vec::new();
        for (target, (a, b)) in self.targets.iter().enumerate() {
            ring.run().check()?;
            // The leading columns cancel. Only scan the span reached by
            // the remaining input columns and by pivots actually used.
            for (index, value) in a.values(self, elements).skip(1) {
                scratch[index] = value;
            }
            for (index, value) in b.values(self, elements).skip(1) {
                scratch[index] += field.p - value;
            }
            let mut index = self.row(a)[0] as usize + 1;
            let mut end =
                1 + *self.row(a).last().unwrap().max(self.row(b).last().unwrap()) as usize;
            while index < end {
                // Pivots have strictly lower tails. Consuming a slot clears
                // it permanently for this target, eliminating a full clear.
                let raw = std::mem::take(&mut scratch[index]);
                if raw != 0 {
                    let value = field.reduce(raw);
                    if value != 0 {
                        if let Some(pivot) = &echelon[index] {
                            let factor = field.p - value;
                            match pivot {
                                Pivot::Old(row) => {
                                    end = end.max(*self.row(row).last().unwrap() as usize + 1);
                                    for (column, entry) in row.values(self, elements).skip(1) {
                                        scatter(&mut scratch, &field, factor, column, entry);
                                    }
                                }
                                Pivot::New(row) => {
                                    if let Some(&(last, _)) = row.last() {
                                        end = end.max(last as usize + 1);
                                    }
                                    for &(column, entry) in row {
                                        scatter(
                                            &mut scratch,
                                            &field,
                                            factor,
                                            column as usize,
                                            u64::from(entry),
                                        );
                                    }
                                }
                            }
                        } else {
                            free.push((index as u32, value as u32));
                        }
                    }
                }
                index += 1;
                if index.is_multiple_of(4096) {
                    ring.run().check()?;
                }
            }
            if let Some(&(lead, value)) = free.first() {
                let inverse = ring
                    .modulus
                    .inverse(u64::from(value))
                    .ok_or(PolynomialError::NotInvertible)?;
                let mut polynomial = Sparse::with_capacity(width, free.len());
                for (column, value) in &mut free {
                    *value = field.reduce(u64::from(*value) * inverse) as u32;
                    layout.unpack(self.columns[*column as usize], &mut decoded);
                    polynomial.push(&decoded, u64::from(*value));
                }
                free.remove(0);
                echelon[lead as usize] = Some(Pivot::New(std::mem::take(&mut free)));
                result.push(plain(polynomial));
                emitted.push(target);
            }
        }
        Ok(result)
    }
}

#[inline]
fn scatter(scratch: &mut [u64], field: &Field, factor: u64, column: usize, entry: u64) {
    let slot = &mut scratch[column];
    *slot += entry * factor;
    if *slot >= 1 << 63 {
        *slot = field.reduce(*slot);
    }
}

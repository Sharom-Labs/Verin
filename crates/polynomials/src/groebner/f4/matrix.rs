//! The Macaulay matrix of one step, and its reduction to echelon form.
//!
//! A reducer is a multiple of a basis polynomial and the only one with its
//! leading monomial. The columns are the leading monomials of the reducers
//! and then the free ones, both in decreasing order. The other rows are
//! reduced one after the other, in a dense vector of accumulators, by the
//! reducers and by the rows before them.

use std::collections::HashSet;

use crate::PolynomialError;

use super::field::Field;
use super::monomials::{Layout, Overflow, Table};
use super::pace::{Pace, Stop};

const NONE: u32 = u32::MAX;

#[derive(Clone, Copy)]
struct Row {
    /// Where its columns start.
    start: usize,
    polynomial: u32,
}

/// Rows as multiples of basis polynomials, whose coefficients they share.
/// The columns are the monomials of `table`, sorted by [`Matrix::sort`].
pub(super) struct Matrix {
    pub(super) table: Table,
    columns: Vec<u32>,
    rows: Vec<Row>,
    /// The reducer with this leading monomial, or [`NONE`].
    reducer: Vec<u32>,
    lower: Vec<u32>,
    /// The monomials by column.
    order: Vec<u32>,
    /// The first free column.
    free: usize,
}

/// A row of the echelon form: its columns ascend, the first coefficient
/// is 1.
#[derive(Clone, Debug)]
pub(super) struct Reduced<C> {
    pub(super) columns: Vec<u32>,
    pub(super) coefficients: Vec<C>,
}

/// The new rows of an echelon form, by increasing leading monomial.
pub(super) type Found<C> = Vec<Reduced<C>>;

impl Matrix {
    pub(super) fn new() -> Matrix {
        Matrix {
            table: Table::new(),
            columns: Vec::new(),
            rows: Vec::new(),
            reducer: Vec::new(),
            lower: Vec::new(),
            order: Vec::new(),
            free: 0,
        }
    }

    pub(super) fn clear(&mut self) {
        self.table.clear();
        self.columns.clear();
        self.rows.clear();
        self.reducer.clear();
        self.lower.clear();
        self.order.clear();
        self.free = 0;
    }

    /// Add `factor` times the polynomial as a row: as the reducer of its
    /// leading monomial if `reduces` and there is none yet.
    pub(super) fn add(
        &mut self,
        layout: &Layout,
        basis: &Table,
        monomials: &[u32],
        polynomial: u32,
        factor: &[u64],
        reduces: bool,
    ) -> Result<(), Overflow> {
        let start = self.columns.len();
        self.table
            .insert_products(layout, factor, basis, monomials, &mut self.columns)?;
        self.reducer.resize(self.table.len(), NONE);
        let row = self.rows.len() as u32;
        self.rows.push(Row { start, polynomial });
        let lead = self.columns[start] as usize;
        if reduces && self.reducer[lead] == NONE {
            self.reducer[lead] = row;
        } else {
            self.lower.push(row);
        }
        Ok(())
    }

    /// Whether a reducer has this leading monomial.
    pub(super) fn has_reducer(&self, monomial: u32) -> bool {
        self.reducer[monomial as usize] != NONE
    }

    /// Number the columns by decreasing monomial.
    pub(super) fn sort(&mut self, layout: &Layout) {
        let table = &self.table;
        let (mut order, mut free): (Vec<u32>, Vec<u32>) =
            (0..table.len() as u32).partition(|&monomial| self.has_reducer(monomial));
        order.sort_unstable_by(|&a, &b| table.compare(layout, b, a));
        free.sort_unstable_by(|&a, &b| table.compare(layout, b, a));
        self.free = order.len();
        order.append(&mut free);
        let mut column = vec![0; order.len()];
        for (index, &monomial) in order.iter().enumerate() {
            column[monomial as usize] = index as u32;
        }
        for entry in &mut self.columns {
            *entry = column[*entry as usize];
        }
        self.reducer = order
            .iter()
            .map(|&monomial| self.reducer[monomial as usize])
            .collect();
        self.order = order;
    }

    /// Whether the tails of the lower rows have none of the columns `leads`,
    /// and there are no reducers: the echelon form is what is there already.
    pub(super) fn is_reduced(&self, leads: &HashSet<u32>) -> bool {
        // Only lower rows are left then.
        let starts: HashSet<usize> = self.rows.iter().map(|row| row.start).collect();
        self.free == 0
            && self
                .columns
                .iter()
                .enumerate()
                .all(|(index, column)| starts.contains(&index) || !leads.contains(column))
    }

    /// The number of entries, and of columns.
    pub(super) fn size(&self) -> (usize, usize) {
        (self.columns.len(), self.table.len())
    }

    /// The polynomial of a row.
    pub(super) fn polynomial(&self, row: u32) -> usize {
        self.rows[row as usize].polynomial as usize
    }

    /// The polynomial of the reducer that leads a column.
    pub(super) fn reducer(&self, column: usize) -> usize {
        self.polynomial(self.reducer[column])
    }

    /// The row of the reducer that leads a column.
    pub(super) fn reducing_row(&self, column: usize) -> u32 {
        self.reducer[column]
    }

    /// The column of the leading monomial of a row.
    pub(super) fn leading(&self, row: u32) -> u32 {
        self.columns[self.rows[row as usize].start]
    }

    /// The number of reducers, whose columns come first.
    pub(super) fn reducers(&self) -> usize {
        self.free
    }

    /// The monomial of a column.
    pub(super) fn monomial<'a>(&'a self, layout: &Layout, column: u32) -> &'a [u64] {
        self.table.words(layout, self.order[column as usize])
    }

    /// The rows without a pivot of their own.
    pub(super) fn lower(&self) -> &[u32] {
        &self.lower
    }

    fn row<'a, C>(&'a self, row: u32, polynomials: &'a [Vec<C>]) -> (&'a [u32], &'a [C]) {
        let Row { start, polynomial } = self.rows[row as usize];
        let coefficients = &polynomials[polynomial as usize];
        (&self.columns[start..][..coefficients.len()], coefficients)
    }

    /// Write `row` as a combination of the reducers and of `basis`, which
    /// has the columns `columns`: the factors of the reducers by column,
    /// then those of the basis. `None` when that is not possible.
    pub(super) fn combination<F: Field>(
        &self,
        field: F,
        polynomials: &[Vec<F::Coefficient>],
        row: u32,
        columns: &[Vec<u32>],
        basis: &[Vec<F::Coefficient>],
        pace: &Pace<'_>,
    ) -> Result<Option<Vec<F::Coefficient>>, Stop> {
        pace.charge((self.order.len() * F::LANES) as u64)?;
        let mut dense = vec![F::Accumulator::default(); self.order.len()];
        let (at, by) = self.row(row, polynomials);
        for (&column, &coefficient) in at.iter().zip(by) {
            dense[column as usize] = field.load(coefficient);
        }
        let mut factors = vec![field.element(0); self.free + basis.len()];
        let leads = (0..self.free).chain(columns.iter().map(|c| c[0] as usize));
        for (index, lead) in leads.enumerate() {
            let Some(factor) = field.reduce(dense[lead]) else {
                continue;
            };
            factors[index] = factor;
            let (at, by) = if index < self.free {
                self.row(self.reducer[index], polynomials)
            } else {
                let own = index - self.free;
                (&columns[own][..], &basis[own][..])
            };
            charge_row::<F>(pace, at.len())?;
            for (&column, &coefficient) in at.iter().zip(by) {
                let slot = &mut dense[column as usize];
                *slot = field.subtract_product(*slot, factor, coefficient);
            }
        }
        let zero = dense.iter().all(|&slot| field.reduce(slot).is_none());
        Ok(zero.then_some(factors))
    }

    /// The rows of the reduced echelon form of the reducers and `rows` that
    /// no reducer leads, by increasing leading monomial, and those of `rows`
    /// that were not combinations of the ones before them. Rows after the
    /// first `enough` of the latter are not looked at.
    pub(super) fn echelon<F: Field>(
        &self,
        field: F,
        polynomials: &[Vec<F::Coefficient>],
        rows: &[u32],
        enough: usize,
        pace: &Pace<'_>,
    ) -> Result<(Found<F::Coefficient>, Vec<u32>), Stop> {
        let mut dense = vec![F::Accumulator::default(); self.order.len()];
        let mut found: Found<F::Coefficient> = Vec::new();
        let mut leads = vec![NONE; self.order.len()];
        let mut useful = Vec::new();
        for &number in rows {
            if found.len() == enough {
                break;
            }
            let row = self.row(number, polynomials);
            let new = self.eliminate(field, polynomials, row, &found, &leads, &mut dense, pace)?;
            if let Some(new) = new {
                leads[new.columns[0] as usize] = found.len() as u32;
                found.push(new);
                useful.push(number);
            }
        }
        // The rows reduce each other, the one with the least lead first.
        let mut order: Vec<usize> = (0..found.len()).collect();
        order.sort_by_key(|&index| std::cmp::Reverse(found[index].columns[0]));
        for &index in &order {
            let lead = found[index].columns[0] as usize;
            let tail = &found[index].columns[1..];
            if tail.iter().any(|&column| leads[column as usize] != NONE) {
                // Not by itself.
                leads[lead] = NONE;
                let row = (&found[index].columns[..], &found[index].coefficients[..]);
                let new =
                    self.eliminate(field, polynomials, row, &found, &leads, &mut dense, pace)?;
                found[index] = new.expect("the leading term stays");
                leads[lead] = index as u32;
            }
        }
        found.sort_by_key(|row| std::cmp::Reverse(row.columns[0]));
        Ok((found, useful))
    }

    /// `row` reduced and made monic, or `None` for zero. `dense` is zero
    /// before and after.
    #[allow(clippy::too_many_arguments)]
    fn eliminate<F: Field>(
        &self,
        field: F,
        polynomials: &[Vec<F::Coefficient>],
        row: (&[u32], &[F::Coefficient]),
        found: &[Reduced<F::Coefficient>],
        leads: &[u32],
        dense: &mut [F::Accumulator],
        pace: &Pace<'_>,
    ) -> Result<Option<Reduced<F::Coefficient>>, Stop> {
        for (&column, &coefficient) in row.0.iter().zip(row.1) {
            dense[column as usize] = field.load(coefficient);
        }
        let mut columns = Vec::new();
        let mut coefficients = Vec::new();
        // The columns of reducers come first, also when a free one leads.
        let start = row.0.iter().min().map_or(0, |&column| column as usize);
        pace.charge(((dense.len() - start) * F::LANES) as u64)?;
        for index in start..dense.len() {
            let Some(factor) = field.reduce(std::mem::take(&mut dense[index])) else {
                continue;
            };
            let (at, by) = if index < self.free {
                self.row(self.reducer[index], polynomials)
            } else if leads[index] != NONE {
                let other = &found[leads[index] as usize];
                (&other.columns[..], &other.coefficients[..])
            } else {
                columns.push(index as u32);
                coefficients.push(factor);
                continue;
            };
            charge_row::<F>(pace, at.len())?;
            for (&column, &coefficient) in at[1..].iter().zip(&by[1..]) {
                let slot = &mut dense[column as usize];
                *slot = field.subtract_product(*slot, factor, coefficient);
            }
        }
        let Some(&lead) = coefficients.first() else {
            return Ok(None);
        };
        // Only a composite modulus has no inverse for it.
        let scale = field.inverse(lead).ok_or(PolynomialError::NotInvertible)?;
        for coefficient in &mut coefficients {
            *coefficient = field.multiply(*coefficient, scale);
        }
        Ok(Some(Reduced {
            columns,
            coefficients,
        }))
    }
}

/// Count the subtraction of a multiple of a row.
#[inline]
fn charge_row<F: Field>(pace: &Pace<'_>, terms: usize) -> Result<(), Stop> {
    pace.charge((8 + terms * F::LANES) as u64)
}

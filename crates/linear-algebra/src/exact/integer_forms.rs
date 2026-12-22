//! Integer normal forms via unimodular elementary transformations.

use verin_execution::Run;
use verin_kernel::{Error, Integer};

pub(crate) struct IntMatrix {
    pub rows: usize,
    pub columns: usize,
    pub entries: Vec<Integer>,
}

impl IntMatrix {
    fn identity(size: usize) -> Self {
        let mut entries = vec![Integer::ZERO; size * size];
        for i in 0..size {
            entries[i * size + i] = Integer::ONE;
        }
        Self {
            rows: size,
            columns: size,
            entries,
        }
    }

    fn get(&self, row: usize, column: usize) -> &Integer {
        &self.entries[row * self.columns + column]
    }

    fn swap_rows(&mut self, i: usize, j: usize) {
        for column in 0..self.columns {
            self.entries
                .swap(i * self.columns + column, j * self.columns + column);
        }
    }

    fn swap_columns(&mut self, i: usize, j: usize) {
        for row in 0..self.rows {
            self.entries
                .swap(row * self.columns + i, row * self.columns + j);
        }
    }

    fn negate_row(&mut self, r: usize) {
        let start = r * self.columns;
        for value in &mut self.entries[start..start + self.columns] {
            *value = value.negate();
        }
    }

    fn subtract_row(
        &mut self,
        target: usize,
        source: usize,
        q: &Integer,
        run: &Run,
    ) -> Result<(), Error> {
        if !q.is_zero() {
            for c in 0..self.columns {
                let product = self.get(source, c).multiply(q, run)?;
                let offset = target * self.columns + c;
                self.entries[offset] = self.entries[offset].subtract(&product);
            }
        }
        Ok(())
    }

    fn subtract_column(
        &mut self,
        target: usize,
        source: usize,
        q: &Integer,
        run: &Run,
    ) -> Result<(), Error> {
        if !q.is_zero() {
            for r in 0..self.rows {
                let product = self.get(r, source).multiply(q, run)?;
                let offset = r * self.columns + target;
                self.entries[offset] = self.entries[offset].subtract(&product);
            }
        }
        Ok(())
    }
}

struct RowReduction {
    a: IntMatrix,
    u: IntMatrix,
}

impl RowReduction {
    fn new(a: IntMatrix) -> Self {
        let u = IntMatrix::identity(a.rows);
        Self { a, u }
    }

    fn swap(&mut self, i: usize, j: usize) {
        self.a.swap_rows(i, j);
        self.u.swap_rows(i, j);
    }

    fn make_positive(&mut self, row: usize, col: usize) {
        if self.a.get(row, col).is_negative() {
            self.a.negate_row(row);
            self.u.negate_row(row);
        }
    }

    fn subtract(
        &mut self,
        target: usize,
        source: usize,
        q: &Integer,
        run: &Run,
    ) -> Result<(), Error> {
        self.a.subtract_row(target, source, q, run)?;
        self.u.subtract_row(target, source, q, run)
    }

    /// Euclidean step on one pivot column; clear the target entry or
    /// swap a strictly smaller nonzero remainder into the pivot position.
    fn reduce(&mut self, pivot: usize, row: usize, col: usize, run: &Run) -> Result<bool, Error> {
        let (q, r) = self
            .a
            .get(row, col)
            .divide_floor(self.a.get(pivot, col), run)?;
        self.subtract(row, pivot, &q, run)?;
        if r.is_zero() {
            Ok(false)
        } else {
            self.swap(row, pivot);
            Ok(true)
        }
    }
}

/// Row Hermite form U·A = H, with positive pivots and residues above
/// each pivot in [0, pivot). The nonzero rows precede the zero rows.
pub(crate) fn hermite(a: IntMatrix, run: &Run) -> Result<[IntMatrix; 2], Error> {
    let mut r = RowReduction::new(a);
    let mut k = 0;
    for col in 0..r.a.columns {
        run.check()?;
        let Some(row) = (k..r.a.rows).find(|&i| !r.a.get(i, col).is_zero()) else {
            continue;
        };
        r.swap(k, row);
        for i in k + 1..r.a.rows {
            while !r.a.get(i, col).is_zero() {
                run.check()?;
                r.reduce(k, i, col, run)?;
            }
        }
        r.make_positive(k, col);
        for i in 0..k {
            run.check()?;
            let q = r.a.get(i, col).divide_floor(r.a.get(k, col), run)?.0;
            r.subtract(i, k, &q, run)?;
        }
        k += 1;
        if k == r.a.rows {
            break;
        }
    }
    Ok([r.u, r.a])
}

/// Smith form U·A·V = S with positive nonzero diagonal entries, each
/// dividing the next. A pivot is finalized only when it divides the
/// whole remaining submatrix, not just its own row and column.
pub(crate) fn smith(a: IntMatrix, run: &Run) -> Result<[IntMatrix; 3], Error> {
    let mut r = RowReduction::new(a);
    let mut v = IntMatrix::identity(r.a.columns);
    for k in 0..r.a.rows.min(r.a.columns) {
        run.check()?;
        let Some((i, j)) = nonzero(&r.a, k, run)? else {
            break;
        };
        r.swap(k, i);
        r.a.swap_columns(k, j);
        v.swap_columns(k, j);
        'pivot: loop {
            run.check()?;
            for i in k + 1..r.a.rows {
                if !r.a.get(i, k).is_zero() && r.reduce(k, i, k, run)? {
                    continue 'pivot;
                }
            }
            for j in k + 1..r.a.columns {
                if r.a.get(k, j).is_zero() {
                    continue;
                }
                let (q, remainder) = r.a.get(k, j).divide_floor(r.a.get(k, k), run)?;
                r.a.subtract_column(j, k, &q, run)?;
                v.subtract_column(j, k, &q, run)?;
                if !remainder.is_zero() {
                    r.a.swap_columns(k, j);
                    v.swap_columns(k, j);
                    continue 'pivot;
                }
            }
            if let Some(row) = not_divisible(&r.a, k, run)? {
                // Add a trailing row to expose a non-divisible entry in the
                // pivot row. The next column reduction shrinks the pivot.
                r.subtract(k, row, &Integer::from_i64(-1), run)?;
            } else {
                break;
            }
        }
        r.make_positive(k, k);
    }
    Ok([r.u, r.a, v])
}

fn nonzero(a: &IntMatrix, start: usize, run: &Run) -> Result<Option<(usize, usize)>, Error> {
    for i in start..a.rows {
        run.check()?;
        for j in start..a.columns {
            if !a.get(i, j).is_zero() {
                return Ok(Some((i, j)));
            }
        }
    }
    Ok(None)
}

fn not_divisible(a: &IntMatrix, k: usize, run: &Run) -> Result<Option<usize>, Error> {
    let pivot = a.get(k, k);
    if pivot.abs() == Integer::ONE {
        return Ok(None);
    }
    for i in k + 1..a.rows {
        run.check()?;
        for j in k + 1..a.columns {
            if !a.get(i, j).divide_floor(pivot, run)?.1.is_zero() {
                return Ok(Some(i));
            }
        }
    }
    Ok(None)
}

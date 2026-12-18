//! Dense row-major arithmetic. The adapter supplies rectangular matrices and
//! checks dimensions. Each pivot reads a frozen matrix, so eliminating one
//! row never changes the data used to eliminate another.
use super::gaussian::Gaussian;
use verin_arithmetic::ArithmeticError;
use verin_execution::Run;

pub struct PointMatrix {
    pub rows: usize,
    pub columns: usize,
    pub entries: Vec<Gaussian>,
}

pub(super) trait Grid {
    fn cell(
        &self,
        a: &PointMatrix,
        b: &PointMatrix,
        i: usize,
        j: usize,
        run: &Run,
    ) -> Result<Gaussian, ArithmeticError>;
}

pub(super) fn build<G: Grid>(
    grid: &G,
    a: &PointMatrix,
    b: &PointMatrix,
    rows: usize,
    columns: usize,
    run: &Run,
) -> Result<PointMatrix, ArithmeticError> {
    let count = rows * columns;
    let mut entries = Vec::with_capacity(count);
    let mut k = 0;
    while k < count {
        entries.push(grid.cell(a, b, k / columns, k % columns, run)?);
        k += 1;
    }
    Ok(PointMatrix {
        rows,
        columns,
        entries,
    })
}

struct Product;
impl Grid for Product {
    fn cell(
        &self,
        a: &PointMatrix,
        b: &PointMatrix,
        i: usize,
        j: usize,
        run: &Run,
    ) -> Result<Gaussian, ArithmeticError> {
        let mut sum = Gaussian::ZERO;
        let mut k = 0;
        while k < a.columns {
            sum = accumulate(&sum, a.at(i, k), b.at(k, j), run)?;
            k += 1;
        }
        Ok(sum)
    }
}

struct Identity;
impl Grid for Identity {
    fn cell(
        &self,
        _: &PointMatrix,
        _: &PointMatrix,
        i: usize,
        j: usize,
        _: &Run,
    ) -> Result<Gaussian, ArithmeticError> {
        Ok(if i == j {
            Gaussian::ONE
        } else {
            Gaussian::ZERO
        })
    }
}

impl PointMatrix {
    pub fn at(&self, row: usize, column: usize) -> &Gaussian {
        &self.entries[row * self.columns + column]
    }
    pub fn multiply(&self, other: &PointMatrix, run: &Run) -> Result<PointMatrix, ArithmeticError> {
        run.check()?;
        build(&Product, self, other, self.rows, other.columns, run)
    }
    pub fn identity(&self, run: &Run) -> Result<PointMatrix, ArithmeticError> {
        build(&Identity, self, self, self.rows, self.rows, run)
    }
    pub fn power(&self, mut n: usize, run: &Run) -> Result<PointMatrix, ArithmeticError> {
        let mut value = self.identity(run)?;
        while n > 0 {
            value = value.multiply(self, run)?;
            n -= 1;
        }
        Ok(value)
    }
    pub fn is_zero(&self) -> bool {
        let mut k = 0;
        while k < self.entries.len() {
            if !self.entries[k].is_zero() {
                break;
            }
            k += 1;
        }
        k == self.entries.len()
    }
}
/// Swap the selected row into place, scale it and clear its column in
/// all other rows. The scale is computed just once per pivot.
struct Pivot {
    row: usize,
    column: usize,
    found: usize,
    scale: Gaussian,
}
impl Grid for Pivot {
    fn cell(
        &self,
        a: &PointMatrix,
        _: &PointMatrix,
        i: usize,
        j: usize,
        run: &Run,
    ) -> Result<Gaussian, ArithmeticError> {
        let source = if i == self.found { self.row } else { i };
        let normalized = a.at(self.found, j).multiply(&self.scale, run)?;
        if i == self.row {
            return Ok(normalized);
        }
        let factor = a.at(source, self.column);
        let term = factor.multiply(&normalized, run)?;
        a.at(source, j).add(&term.negate(), run)
    }
}

fn search(a: &PointMatrix, mut i: usize, j: usize) -> usize {
    while i < a.rows {
        if !a.at(i, j).is_zero() {
            break;
        }
        i += 1;
    }
    i
}

pub struct PointReduction {
    pub reduced: PointMatrix,
    pub pivots: Vec<usize>,
    pub determinant: Gaussian,
}

fn advance(
    mut state: PointReduction,
    j: usize,
    run: &Run,
) -> Result<PointReduction, ArithmeticError> {
    run.check()?;
    let a = &state.reduced;
    let row = state.pivots.len();
    let found = search(a, row, j);
    if found == a.rows {
        return Ok(state);
    }
    let x = a.at(found, j);
    let scale = x.reciprocal(run)?;
    let pivot = Pivot {
        row,
        column: j,
        found,
        scale,
    };
    let det = state.determinant.multiply(x, run)?;
    state.determinant = if found == row { det } else { det.negate() };
    state.reduced = build(&pivot, a, a, a.rows, a.columns, run)?;
    state.pivots.push(j);
    Ok(state)
}

pub fn row_reduce(a: PointMatrix, run: &Run) -> Result<PointReduction, ArithmeticError> {
    let width = a.columns;
    let mut state = PointReduction {
        reduced: a,
        pivots: Vec::new(),
        determinant: Gaussian::ONE,
    };
    let mut j = 0;
    while j < width {
        state = advance(state, j, run)?;
        j += 1;
    }
    if state.pivots.len() != width {
        state.determinant = Gaussian::ZERO;
    }
    Ok(state)
}

fn accumulate(
    s: &Gaussian,
    x: &Gaussian,
    y: &Gaussian,
    run: &Run,
) -> Result<Gaussian, ArithmeticError> {
    s.add(&x.multiply(y, run)?, run)
}

/// A signed minor. Skipping the selected indices, rather than splicing a
/// vector, also covers a singleton: the empty determinant is one.
struct Minor {
    row: usize,
    column: usize,
}

fn skip(index: usize, removed: usize) -> usize {
    if index < removed { index } else { index + 1 }
}

impl Grid for Minor {
    fn cell(
        &self,
        a: &PointMatrix,
        _: &PointMatrix,
        i: usize,
        j: usize,
        _: &Run,
    ) -> Result<Gaussian, ArithmeticError> {
        Ok(a.at(skip(i, self.row), skip(j, self.column)).clone())
    }
}

impl PointMatrix {
    pub fn cofactor(
        &self,
        row: usize,
        column: usize,
        run: &Run,
    ) -> Result<Gaussian, ArithmeticError> {
        let n = self.rows - 1;
        let minor = build(&Minor { row, column }, self, self, n, n, run)?;
        let det = row_reduce(minor, run)?.determinant;
        Ok(if (row + column) % 2 == 1 {
            det.negate()
        } else {
            det
        })
    }

    pub fn same(&self, other: &PointMatrix) -> bool {
        if self.rows != other.rows || self.columns != other.columns {
            return false;
        }
        let mut k = 0;
        while k < self.entries.len() {
            if self.entries[k] != other.entries[k] {
                break;
            }
            k += 1;
        }
        k == self.entries.len()
    }

    pub fn solves(
        &self,
        x: &PointMatrix,
        rhs: &PointMatrix,
        run: &Run,
    ) -> Result<bool, ArithmeticError> {
        Ok(self.multiply(x, run)?.same(rhs))
    }

    pub fn inverse_of(&self, a: &PointMatrix, run: &Run) -> Result<bool, ArithmeticError> {
        a.solves(self, &a.identity(run)?, run)
    }

    pub fn check_power(
        &self,
        n: usize,
        negative: bool,
        r: &PointMatrix,
        run: &Run,
    ) -> Result<bool, ArithmeticError> {
        let expected = self.power(n, run)?;
        if negative {
            return expected.inverse_of(r, run);
        }
        Ok(expected.same(r))
    }

    fn lead(&self, i: usize) -> usize {
        let mut j = 0;
        while j < self.columns {
            if !self.at(i, j).is_zero() {
                break;
            }
            j += 1;
        }
        j
    }

    /// Strictly increasing leading indices, except for trailing zero rows.
    pub fn is_echelon(&self) -> bool {
        let mut i = 0;
        let mut minimum = 0;
        while i < self.rows {
            let j = self.lead(i);
            if j < minimum {
                break;
            }
            minimum = if j == self.columns { j } else { j + 1 };
            i += 1;
        }
        i == self.rows
    }
}

/// Project a rectangle or one column of an existing matrix. The adapter
/// supplies vectors in the order claimed, not a choice of pivot indices.
struct Projection {
    first: usize,
}
impl Grid for Projection {
    fn cell(
        &self,
        a: &PointMatrix,
        _: &PointMatrix,
        i: usize,
        j: usize,
        _: &Run,
    ) -> Result<Gaussian, ArithmeticError> {
        Ok(a.at(i, self.first + j).clone())
    }
}

impl PointMatrix {
    pub fn column_is(&self, j: usize, v: &PointMatrix, run: &Run) -> Result<bool, ArithmeticError> {
        Ok(build(&Projection { first: j }, self, self, self.rows, 1, run)?.same(v))
    }
}

/// The adapter has already checked the individual kernel products.
pub fn kernel_size(
    a: PointMatrix,
    stacked: PointMatrix,
    run: &Run,
) -> Result<bool, ArithmeticError> {
    let count = stacked.rows;
    let n = a.columns;
    let independent = row_reduce(stacked, run)?.pivots.len() == count;
    let rank = row_reduce(a, run)?.pivots.len();
    Ok(independent && count == n - rank)
}

/// Reducing the stack once gives both the independence test and the
/// canonical rows to compare with the nonzero part of the input's RREF.
pub fn row_basis(a: PointMatrix, stacked: PointMatrix, run: &Run) -> Result<bool, ArithmeticError> {
    let count = stacked.rows;
    let s = row_reduce(stacked, run)?;
    if s.pivots.len() != count {
        return Ok(false);
    }
    let t = row_reduce(a, run)?;
    if t.pivots.len() != count {
        return Ok(false);
    }
    let r = &t.reduced;
    let top = build(&Projection { first: 0 }, r, r, count, r.columns, run)?;
    Ok(s.reduced.same(&top))
}

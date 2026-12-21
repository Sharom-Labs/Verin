//! Fraction-free elimination (Bareiss) over the entry domain.
//!
//! Step `k` replaces each entry `e` of a non-pivot row by
//! `(pivot·e − left·above) / previous`, with `previous` the step before's
//! pivot; by Sylvester's identity every entry is then a minor of the
//! input, so each division is exact and entries never grow beyond a minor.
//! Below the pivots only, this is Bareiss's determinant; on every row it
//! is fraction-free Gauss-Jordan, which ends with each pivot row's pivot
//! equal to the last pivot `D`, so the reduced row echelon form is the
//! result divided by `D`.
//!
//! The same steps run on polynomials over the Gaussian integers
//! ([`Arithmetic`]) and, when the matrix has no variables, on the Gaussian
//! integers themselves ([`Numbers`]): no terms, keys, or accumulator.

use verin_execution::Run;
use verin_kernel::Error;

use super::gaussian::{Gaussian, Prepared};
use super::polynomial::{Arithmetic, Polynomial};

/// A value elimination works on.
pub(crate) trait Value: Clone + PartialEq {
    fn zero() -> Self;
    fn one() -> Self;
    fn is_zero(&self) -> bool;
    fn negate(&self) -> Self;
}

impl Value for Polynomial {
    fn zero() -> Self {
        Polynomial::zero()
    }
    fn one() -> Self {
        Polynomial::one()
    }
    fn is_zero(&self) -> bool {
        Polynomial::is_zero(self)
    }
    fn negate(&self) -> Self {
        Polynomial::negate(self)
    }
}

impl Value for Gaussian {
    fn zero() -> Self {
        Gaussian::ZERO
    }
    fn one() -> Self {
        Gaussian::ONE
    }
    fn is_zero(&self) -> bool {
        Gaussian::is_zero(self)
    }
    fn negate(&self) -> Self {
        Gaussian::negate(self)
    }
}

/// One elimination step's pivot and divisor.
pub(crate) struct Step<'a, V> {
    pub(crate) pivot: &'a V,
    pub(crate) previous: &'a V,
}

/// The exact arithmetic elimination needs.
pub(crate) trait Ring {
    type Value: Value;

    fn run(&self) -> &Run;

    /// Called once per step, before its updates, so a ring can prepare to
    /// multiply by the pivot and divide by `previous` many times.
    fn begin_step(&mut self, step: &Step<'_, Self::Value>) -> Result<(), Error>;

    /// `(pivot·entry − left·above) / previous`, which divides exactly.
    fn cross(
        &mut self,
        step: &Step<'_, Self::Value>,
        entry: &Self::Value,
        left: &Self::Value,
        above: &Self::Value,
    ) -> Result<Self::Value, Error>;

    /// `pivot·entry / previous`, which divides exactly.
    fn rescale(
        &mut self,
        step: &Step<'_, Self::Value>,
        entry: &Self::Value,
    ) -> Result<Self::Value, Error>;

    /// Whether `entry = c · base` for a number `c` (`base` nonzero).
    fn is_constant_multiple(
        &mut self,
        entry: &Self::Value,
        base: &Self::Value,
    ) -> Result<bool, Error>;

    /// `Σ left[k] · right[k]`.
    fn dot(&mut self, left: &[&Self::Value], right: &[&Self::Value]) -> Result<Self::Value, Error>;
}

impl<'r> Ring for Arithmetic<'r> {
    type Value = Polynomial;

    fn run(&self) -> &Run {
        self.run
    }

    fn begin_step(&mut self, _step: &Step<'_, Polynomial>) -> Result<(), Error> {
        Ok(())
    }

    fn cross(
        &mut self,
        step: &Step<'_, Polynomial>,
        entry: &Polynomial,
        left: &Polynomial,
        above: &Polynomial,
    ) -> Result<Polynomial, Error> {
        Arithmetic::cross(self, step.pivot, entry, left, above, step.previous)
    }

    fn rescale(
        &mut self,
        step: &Step<'_, Polynomial>,
        entry: &Polynomial,
    ) -> Result<Polynomial, Error> {
        let product = self.multiply(step.pivot, entry)?;
        self.divide_exact(&product, step.previous)?
            .ok_or_else(not_exact)
    }

    fn is_constant_multiple(
        &mut self,
        entry: &Polynomial,
        base: &Polynomial,
    ) -> Result<bool, Error> {
        is_constant_multiple(self, entry, base)
    }

    fn dot(&mut self, left: &[&Polynomial], right: &[&Polynomial]) -> Result<Polynomial, Error> {
        Arithmetic::dot(self, left, right)
    }
}

/// Elimination over the Gaussian integers, for matrices of numbers.
pub(crate) struct Numbers<'r> {
    run: &'r Run,
    divisor: Prepared,
    unit_pivot: bool,
}

impl<'r> Numbers<'r> {
    pub(crate) fn new(run: &'r Run) -> Self {
        Numbers {
            run,
            divisor: Prepared::One,
            unit_pivot: false,
        }
    }

    #[inline]
    fn product(&self, pivot: &Gaussian, entry: &Gaussian) -> Result<Gaussian, Error> {
        if self.unit_pivot {
            Ok(entry.clone())
        } else {
            pivot.multiply(entry, self.run)
        }
    }
}

impl Ring for Numbers<'_> {
    type Value = Gaussian;

    fn run(&self) -> &Run {
        self.run
    }

    fn begin_step(&mut self, step: &Step<'_, Gaussian>) -> Result<(), Error> {
        self.divisor = Prepared::new(step.previous, self.run)?;
        self.unit_pivot = step.pivot.is_one();
        Ok(())
    }

    #[inline]
    fn cross(
        &mut self,
        step: &Step<'_, Gaussian>,
        entry: &Gaussian,
        left: &Gaussian,
        above: &Gaussian,
    ) -> Result<Gaussian, Error> {
        let top = if self.unit_pivot {
            entry.subtract(&left.multiply(above, self.run)?)
        } else {
            step.pivot.multiply_subtract(entry, left, above, self.run)?
        };
        self.divisor
            .divide_exact(top, self.run)?
            .ok_or_else(not_exact)
    }

    #[inline]
    fn rescale(&mut self, step: &Step<'_, Gaussian>, entry: &Gaussian) -> Result<Gaussian, Error> {
        let top = self.product(step.pivot, entry)?;
        self.divisor
            .divide_exact(top, self.run)?
            .ok_or_else(not_exact)
    }

    fn is_constant_multiple(&mut self, _entry: &Gaussian, _base: &Gaussian) -> Result<bool, Error> {
        Ok(true)
    }

    fn dot(&mut self, left: &[&Gaussian], right: &[&Gaussian]) -> Result<Gaussian, Error> {
        let mut total = Gaussian::ZERO;
        for (a, b) in left.iter().zip(right) {
            if !a.is_zero() && !b.is_zero() {
                total = total.add(&a.multiply(b, self.run)?);
            }
        }
        Ok(total)
    }
}

pub(crate) struct Elimination<V = Polynomial> {
    pub(crate) rows: usize,
    pub(crate) columns: usize,
    pub(crate) entries: Vec<V>,
    /// The pivot columns, in order.
    pub(crate) pivots: Vec<usize>,
    /// The pivot of each step (the leading minors `D_1, D_2, ...`).
    pub(crate) pivot_values: Vec<V>,
    /// Whether an odd number of row swaps happened.
    pub(crate) negated: bool,
}

impl<V: Value> Elimination<V> {
    pub(crate) fn at(&self, row: usize, column: usize) -> &V {
        &self.entries[row * self.columns + column]
    }

    /// The last pivot (`1` before any step).
    pub(crate) fn last_pivot(&self) -> V {
        self.pivot_values.last().cloned().unwrap_or_else(V::one)
    }

    /// `±D_n`, or `None` if the elimination found fewer than `rows` pivots.
    pub(crate) fn determinant(&self) -> Option<V> {
        if self.pivots.len() < self.rows {
            return None;
        }
        let last = self.last_pivot();
        Some(if self.negated { last.negate() } else { last })
    }
}

/// Eliminates `entries` (`rows × columns`, row-major), pivoting only in
/// columns below `pivot_limit`; every row if `every_row` (Gauss-Jordan),
/// else only the rows below each pivot (Bareiss).
pub(crate) fn eliminate<R: Ring>(
    ring: &mut R,
    rows: usize,
    columns: usize,
    entries: Vec<R::Value>,
    pivot_limit: usize,
    every_row: bool,
) -> Result<Elimination<R::Value>, Error> {
    let most = rows.min(columns);
    let mut result = Elimination {
        rows,
        columns,
        entries,
        pivots: Vec::with_capacity(most),
        pivot_values: Vec::with_capacity(most),
        negated: false,
    };
    let mut previous = R::Value::one();
    let mut row = 0;
    for column in 0..pivot_limit.min(columns) {
        if row >= rows {
            break;
        }
        ring.run().check()?;
        let Some(found) = choose_pivot(ring, &result, row, column, &previous)? else {
            continue;
        };
        if found != row {
            for other in 0..columns {
                result
                    .entries
                    .swap(row * columns + other, found * columns + other);
            }
            result.negated = !result.negated;
        }
        // When every earlier column has a pivot, those columns form a
        // block of `previous · I` above this row, and are zero from this
        // row down. The pivot row contributes nothing there, so the update
        // only replaces each earlier row's diagonal entry with `pivot`,
        // without forming a product and dividing it back out. With free
        // columns interleaved, keep the general update instead.
        let leading = every_row && result.pivots.len() == column;
        let first = if every_row && !leading { 0 } else { column };
        let (earlier, rest) = result.entries.split_at_mut(row * columns);
        let (pivot_row, later) = rest.split_at_mut(columns);
        let pivot = pivot_row[column].clone();
        let step = Step {
            pivot: &pivot,
            previous: &previous,
        };
        let same = pivot == previous;
        ring.begin_step(&step)?;
        if every_row {
            for (target, entries) in earlier.chunks_exact_mut(columns).enumerate() {
                ring.run().check()?;
                if leading && !same {
                    entries[target] = pivot.clone();
                }
                update_row(
                    ring,
                    &step,
                    same,
                    column - first,
                    &mut entries[first..],
                    &pivot_row[first..],
                )?;
            }
        }
        for entries in later.chunks_exact_mut(columns) {
            ring.run().check()?;
            update_row(
                ring,
                &step,
                same,
                column - first,
                &mut entries[first..],
                &pivot_row[first..],
            )?;
        }
        result.pivots.push(column);
        result.pivot_values.push(pivot.clone());
        previous = pivot;
        row += 1;
    }
    Ok(result)
}

/// `target ← (pivot·target − target[at]·pivot_row) / previous`, on the
/// tails of two rows from the same column; `at` is the pivot's column in
/// them.
#[inline]
fn update_row<R: Ring>(
    ring: &mut R,
    step: &Step<'_, R::Value>,
    same: bool,
    at: usize,
    target: &mut [R::Value],
    pivot_row: &[R::Value],
) -> Result<(), Error> {
    let left = std::mem::replace(&mut target[at], R::Value::zero());
    let left_nonzero = !left.is_zero();
    if !left_nonzero && same {
        return Ok(());
    }
    for (index, (entry, above)) in target.iter_mut().zip(pivot_row).enumerate() {
        if index == at {
            continue;
        }
        if !left_nonzero || above.is_zero() {
            if entry.is_zero() || same {
                continue;
            }
            *entry = ring.rescale(step, entry)?;
        } else {
            *entry = ring.cross(step, entry, &left, above)?;
        }
    }
    Ok(())
}

fn not_exact() -> Error {
    Error::new(
        verin_kernel::ErrorKind::Internal,
        "a fraction-free elimination step did not divide exactly; please report this bug",
    )
}

/// A row at or below `start` whose entry in `column` is nonzero: one whose
/// Gauss-Jordan value (the entry over `previous`) is a number if there is
/// one, else the first.
fn choose_pivot<R: Ring>(
    ring: &mut R,
    result: &Elimination<R::Value>,
    start: usize,
    column: usize,
    previous: &R::Value,
) -> Result<Option<usize>, Error> {
    let mut first = None;
    for row in start..result.rows {
        let entry = result.at(row, column);
        if entry.is_zero() {
            continue;
        }
        if ring.is_constant_multiple(entry, previous)? {
            return Ok(Some(row));
        }
        if first.is_none() {
            first = Some(row);
        }
    }
    Ok(first)
}

/// Whether `entry = c · base` for a number `c` (`base` nonzero).
pub(crate) fn is_constant_multiple(
    arithmetic: &mut Arithmetic<'_>,
    entry: &Polynomial,
    base: &Polynomial,
) -> Result<bool, Error> {
    if entry.terms.len() != base.terms.len()
        || entry.terms.iter().zip(&base.terms).any(|(a, b)| a.0 != b.0)
    {
        return Ok(false);
    }
    if base.terms.len() == 1 {
        return Ok(true);
    }
    let run = arithmetic.run;
    let (lead_entry, lead_base) = (&entry.terms[0].1, &base.terms[0].1);
    for ((_, a), (_, b)) in entry.terms.iter().zip(&base.terms) {
        if a.multiply(lead_base, run)? != b.multiply(lead_entry, run)? {
            return Ok(false);
        }
    }
    Ok(true)
}

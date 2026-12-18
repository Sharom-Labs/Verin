//! Determinantal subresultants over the Gaussian rationals. Vectors are
//! supplied as one-column matrices, with coefficients lowest first.

use verin_arithmetic::ArithmeticError;
use verin_execution::Run;

use super::gaussian::Gaussian;
use super::matrix::{Grid, PointMatrix, build, row_reduce};

pub(crate) enum LastColumn {
    At(Gaussian),
    Coefficient(usize),
}

struct Sylvester {
    first_rows: usize,
    width: usize,
    last: usize,
    mode: LastColumn,
}

fn entry(a: &PointMatrix, leading_column: usize, column: usize) -> Gaussian {
    if column >= leading_column {
        let offset = column - leading_column;
        if offset < a.rows {
            return a.at(a.rows - 1 - offset, 0).clone();
        }
    }
    Gaussian::ZERO
}

impl Sylvester {
    fn coefficient(&self, a: &PointMatrix, b: &PointMatrix, i: usize, j: usize) -> Gaussian {
        if i < self.first_rows {
            entry(a, i, j)
        } else {
            entry(b, i - self.first_rows, j)
        }
    }
}

impl Grid for Sylvester {
    fn cell(
        &self,
        a: &PointMatrix,
        b: &PointMatrix,
        i: usize,
        j: usize,
        run: &Run,
    ) -> Result<Gaussian, ArithmeticError> {
        if j != self.last {
            return Ok(self.coefficient(a, b, i, j));
        }
        match &self.mode {
            LastColumn::At(x) => {
                let mut column = self.last;
                let mut sum = Gaussian::ZERO;
                while column < self.width {
                    let term = self.coefficient(a, b, i, column);
                    sum = sum.multiply(x, run)?.add(&term, run)?;
                    column += 1;
                }
                Ok(sum)
            }
            LastColumn::Coefficient(power) => {
                Ok(self.coefficient(a, b, i, self.width - 1 - *power))
            }
        }
    }
}

/// Compute the determinant with the last column evaluated at a point or
/// replaced with the column of one coefficient. The latter gives a
/// coefficient of the determinant by linearity in its last column.
/// For j=0 this is the resultant, independent of x. An empty vector gives
/// the zero resultant, not a degree-zero input. Higher subresultants of
/// zero inputs are left to the sequence adapter's explicit zero case.
pub(crate) fn determinant(
    a: &PointMatrix,
    b: &PointMatrix,
    j: usize,
    mode: LastColumn,
    run: &Run,
) -> Result<Option<Gaussian>, ArithmeticError> {
    if a.rows == 0 || b.rows == 0 {
        if j == 0 {
            return Ok(Some(Gaussian::ZERO));
        }
        return Ok(None);
    }
    if a.columns != 1 || b.columns != 1 || a.rows > 129 || b.rows > 129 {
        return Ok(None);
    }
    let m = a.rows - 1;
    let n = b.rows - 1;
    if j > m || j > n || (j != 0 && j == n) {
        return Ok(None);
    }
    if let LastColumn::Coefficient(power) = &mode
        && *power > j
    {
        return Ok(None);
    }
    let width = m + n - j;
    let size = width - j;
    if size == 0 {
        return Ok(Some(Gaussian::ONE));
    }
    let grid = Sylvester {
        first_rows: n - j,
        width,
        last: size - 1,
        mode,
    };
    let matrix = build(&grid, a, b, size, size, run)?;
    Ok(Some(row_reduce(matrix, run)?.determinant))
}

/// Apply the discriminant sign and divide by the leading coefficient. The
/// derivative supplied to the resultant has coefficients `i * f[i]`.
pub(crate) fn discriminant_value(
    resultant: &Gaussian,
    leading: &Gaussian,
    degree: usize,
    run: &Run,
) -> Result<Option<Gaussian>, ArithmeticError> {
    if degree == 0 || degree > 128 || leading.is_zero() {
        return Ok(None);
    }
    let inv = leading.reciprocal(run)?;
    let value = resultant.multiply(&inv, run)?;
    if (degree * (degree - 1) / 2) % 2 == 1 {
        Ok(Some(value.negate()))
    } else {
        Ok(Some(value))
    }
}

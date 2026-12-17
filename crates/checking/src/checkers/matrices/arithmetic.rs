//! Dense matrices of exact complex rationals at a sample point, with the
//! few operations the matrix checkers need: products and Gauss-Jordan
//! elimination. Written independently of `cedar-linear-algebra` (which
//! uses Bareiss and Berkowitz), so a bug has to exist in both to slip
//! through.

use cedar_execution::Run;
use cedar_kernel::Error;

use super::super::gaussian::Gaussian;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct PointMatrix {
    pub(crate) rows: usize,
    pub(crate) columns: usize,
    pub(crate) entries: Vec<Gaussian>,
}

impl PointMatrix {
    pub(crate) fn at(&self, row: usize, column: usize) -> &Gaussian {
        &self.entries[row * self.columns + column]
    }

    pub(crate) fn identity(size: usize) -> PointMatrix {
        let mut entries = vec![Gaussian::from_i64(0); size * size];
        for index in 0..size {
            entries[index * size + index] = Gaussian::from_i64(1);
        }
        PointMatrix {
            rows: size,
            columns: size,
            entries,
        }
    }

    pub(crate) fn multiply(&self, other: &PointMatrix, run: &Run) -> Result<PointMatrix, Error> {
        let mut entries = Vec::with_capacity(self.rows * other.columns);
        for row in 0..self.rows {
            for column in 0..other.columns {
                let mut sum = Gaussian::from_i64(0);
                for k in 0..self.columns {
                    sum = sum.add(&self.at(row, k).multiply(other.at(k, column), run)?, run)?;
                }
                entries.push(sum);
            }
        }
        Ok(PointMatrix {
            rows: self.rows,
            columns: other.columns,
            entries,
        })
    }

    pub(crate) fn is_zero(&self) -> bool {
        self.entries.iter().all(Gaussian::is_zero)
    }
}

fn negate(value: &Gaussian) -> Gaussian {
    Gaussian {
        real: value.real.negate(),
        imaginary: value.imaginary.negate(),
    }
}

fn reciprocal(value: &Gaussian, run: &Run) -> Result<Gaussian, Error> {
    let norm = value
        .real
        .multiply(&value.real, run)?
        .add(&value.imaginary.multiply(&value.imaginary, run)?, run)?;
    Ok(Gaussian {
        real: value.real.divide(&norm, run)?,
        imaginary: value.imaginary.negate().divide(&norm, run)?,
    })
}

/// The reduced row echelon form, its pivot columns, and the determinant
/// (for square matrices; the product of the pivots with the swaps' sign).
pub(crate) struct PointReduction {
    pub(crate) reduced: PointMatrix,
    pub(crate) pivots: Vec<usize>,
    pub(crate) determinant: Gaussian,
}

pub(crate) fn row_reduce(matrix: &PointMatrix, run: &Run) -> Result<PointReduction, Error> {
    let mut m = matrix.clone();
    let width = m.columns;
    let mut pivots = Vec::new();
    let mut determinant = Gaussian::from_i64(1);
    let mut row = 0;
    for column in 0..width {
        run.check()?;
        let Some(found) = (row..m.rows).find(|&r| !m.at(r, column).is_zero()) else {
            determinant = Gaussian::from_i64(0);
            continue;
        };
        if row >= m.rows {
            break;
        }
        if found != row {
            for c in 0..width {
                m.entries.swap(row * width + c, found * width + c);
            }
            determinant = negate(&determinant);
        }
        let pivot = m.at(row, column).clone();
        determinant = determinant.multiply(&pivot, run)?;
        let inverse = reciprocal(&pivot, run)?;
        for c in 0..width {
            m.entries[row * width + c] = m.at(row, c).multiply(&inverse, run)?;
        }
        for r in 0..m.rows {
            let factor = m.at(r, column).clone();
            if r == row || factor.is_zero() {
                continue;
            }
            for c in 0..width {
                let term = m.at(row, c).multiply(&factor, run)?;
                m.entries[r * width + c] = m.at(r, c).add(&negate(&term), run)?;
            }
        }
        pivots.push(column);
        row += 1;
    }
    if m.rows != m.columns || pivots.len() < m.rows {
        determinant = Gaussian::from_i64(0);
    }
    Ok(PointReduction {
        reduced: m,
        pivots,
        determinant,
    })
}

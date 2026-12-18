//! Fraction-free elimination over the Stage 3a Gaussian polynomial ring.
//! Storage is row-major; bounds or a failed exact division decline a check.

use verin_execution::Run;
use verin_polynomials::PolynomialError;

use super::identity::GaussianPolynomial as Poly;

type Checked<T> = Result<T, PolynomialError>;

pub(crate) struct Square {
    pub size: usize,
    pub entries: Vec<Poly>,
}

impl Square {
    fn at(&self, i: usize, j: usize) -> &Poly {
        &self.entries[i * self.size + j]
    }
}

pub(crate) struct Signed {
    pub magnitude: Poly,
    pub negative: bool,
}

// Return size if the entire first column vanishes.
fn pivot(a: &Square) -> usize {
    let mut i = 0;
    while i < a.size {
        if !a.at(i, 0).is_zero() {
            return i;
        }
        i += 1;
    }
    i
}

fn entry(
    a: &Square,
    row: usize,
    i: usize,
    j: usize,
    previous: Option<&Poly>,
    run: &Run,
) -> Checked<Poly> {
    // Row zero and the chosen row are interchanged, without copying either.
    let source = if i == row { 0 } else { i };
    let diagonal = a.at(row, 0).multiply(a.at(source, j), run)?;
    let cross = a.at(source, 0).multiply(a.at(row, j), run)?;
    let numerator = diagonal.subtract(&cross, run)?;
    if let Some(previous) = previous {
        numerator.divide_exact(previous, run)
    } else {
        Ok(numerator)
    }
}

fn trailing(a: &Square, row: usize, previous: Option<&Poly>, run: &Run) -> Checked<Square> {
    let size = a.size - 1;
    let count = size * size;
    let mut entries = Vec::with_capacity(count);
    let mut k = 0;
    while k < count {
        entries.push(entry(a, row, k / size + 1, k % size + 1, previous, run)?);
        k += 1;
    }
    Ok(Square { size, entries })
}

fn eliminate(a: &Square, previous: Option<&Poly>, run: &Run) -> Checked<Signed> {
    if a.size == 1 {
        return Ok(Signed {
            magnitude: a.at(0, 0).clone(),
            negative: false,
        });
    }
    let row = pivot(a);
    if row == a.size {
        return Ok(Signed {
            magnitude: a.at(0, 0).clone(),
            negative: false,
        });
    }
    let next = trailing(a, row, previous, run)?;
    let answer = eliminate(&next, Some(a.at(row, 0)), run)?;
    Ok(Signed {
        magnitude: answer.magnitude,
        negative: if row == 0 {
            answer.negative
        } else {
            !answer.negative
        },
    })
}

/// The caller supplies the unit of the common coefficient ring. A signed
/// answer avoids constructing a negated polynomial on each row swap.
pub(crate) fn determinant(a: &Square, one: &Poly, run: &Run) -> Checked<Option<Signed>> {
    if a.size > 16 || a.entries.len() != a.size * a.size {
        return Ok(None);
    }
    if a.size == 0 {
        return Ok(Some(Signed {
            magnitude: one.clone(),
            negative: false,
        }));
    }
    Ok(Some(eliminate(a, None, run)?))
}

fn coefficient<'a>(p: &'a [Poly], shift: usize, col: usize, zero: &'a Poly) -> &'a Poly {
    if shift <= col && col - shift < p.len() {
        &p[p.len() - 1 - (col - shift)]
    } else {
        zero
    }
}

/// The coefficient of x^power in the j-th Sylvester minor. Only the
/// last column varies with power, so it is read directly, not expanded.
pub(crate) fn sylvester(
    f: &[Poly],
    g: &[Poly],
    j: usize,
    power: usize,
    zero: &Poly,
    one: &Poly,
    run: &Run,
) -> Checked<Option<Signed>> {
    if f.is_empty() || g.is_empty() {
        return Ok(if j == 0 && power == 0 {
            Some(Signed {
                magnitude: zero.clone(),
                negative: false,
            })
        } else {
            None
        });
    }
    let m = f.len() - 1;
    let n = g.len() - 1;
    if m > 128 || n > 128 || j > m || j > n || (j != 0 && j == n) || power > j {
        return Ok(None);
    }
    let width = m + n - j;
    let size = width - j;
    if size > 16 {
        return Ok(None);
    }
    let first = n - j;
    let mut entries = Vec::with_capacity(size * size);
    let mut k = 0;
    while k < size * size {
        let row = k / size;
        let col = k % size;
        let col = if col + 1 == size {
            width - 1 - power
        } else {
            col
        };
        let value = if row < first {
            coefficient(f, row, col, zero)
        } else {
            coefficient(g, row - first, col, zero)
        };
        entries.push(value.clone());
        k += 1;
    }
    determinant(&Square { size, entries }, one, run)
}

/// Divide off the leading coefficient and apply the discriminant sign.
pub(crate) fn discriminant_value(
    resultant: &Signed,
    leading: &Poly,
    degree: usize,
    run: &Run,
) -> Checked<Option<Signed>> {
    if degree == 0 || degree > 128 {
        return Ok(None);
    }
    let magnitude = resultant.magnitude.divide_exact(leading, run)?;
    let negative = if degree * (degree - 1) / 2 % 2 == 1 {
        !resultant.negative
    } else {
        resultant.negative
    };
    Ok(Some(Signed {
        magnitude,
        negative,
    }))
}

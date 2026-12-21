//! Small exact solutions can often be recovered from one or two modular
//! images. A nonsingular image proves independence; coordinates are only
//! accepted after exact integer residual checks on the original rows.

use verin_execution::{Interrupt, Run};
use verin_kernel::{Error, Integer, Rational};
use verin_number_theory::Modulus;

use crate::exact::multimodular::{LARGEST_PRIME, Multiplier, select_primes, subtract_scaled};

const PRIME: u64 = (1 << 61) - 1;
const HALF: i64 = 1 << 30; // 2 * (HALF - 1)^2 < PRIME.
pub(super) const MIN_SIZE: usize = 20;

pub(super) struct Image {
    pub(super) pivots: Vec<usize>,
    prime: u64,
    columns: usize,
    entries: Vec<u64>,
    original: Vec<i64>,
}

impl Image {
    /// `columns` includes any appended right sides; only the first `left`
    /// columns are eligible to be pivots.
    pub(super) fn new(
        entries: &[Integer],
        rows: usize,
        left: usize,
        columns: usize,
        run: &Run,
    ) -> Result<Option<Self>, Interrupt> {
        let Some(original) = entries
            .iter()
            .map(Integer::to_i64)
            .collect::<Option<Vec<_>>>()
        else {
            return Ok(None);
        };
        Self::at_prime(original, rows, left, columns, PRIME, run).map(Some)
    }

    fn at_prime(
        original: Vec<i64>,
        rows: usize,
        left: usize,
        columns: usize,
        prime: u64,
        run: &Run,
    ) -> Result<Self, Interrupt> {
        let entries = original
            .iter()
            .map(|&x| x.rem_euclid(prime as i64) as u64)
            .collect();
        let mut image = Self {
            pivots: Vec::new(),
            prime,
            columns,
            entries,
            original,
        };
        let modulus = Modulus::new(prime).expect("a prime is a modulus");
        for column in 0..left {
            run.check()?;
            let rank = image.pivots.len();
            if rank == rows {
                break;
            }
            let trailing = &mut image.entries[rank * columns..];
            let Some(pivot) = trailing
                .chunks_exact(columns)
                .position(|row| row[column] != 0)
            else {
                continue;
            };
            if pivot != 0 {
                let (above, below) = trailing.split_at_mut(pivot * columns);
                above[column..columns].swap_with_slice(&mut below[column..columns]);
            }
            let (source, below) = trailing.split_at_mut(columns);
            let inverse = modulus.inverse(source[column]).expect("nonzero pivot");
            let reciprocal = Multiplier::new(inverse, prime);
            for entry in &mut source[column + 1..] {
                *entry = reciprocal.apply(*entry, prime);
            }
            for row in below.chunks_exact_mut(columns) {
                let factor = row[column];
                if factor != 0 {
                    subtract_scaled(&mut row[column + 1..], &source[column + 1..], factor, prime);
                }
            }
            image.pivots.push(column);
        }
        Ok(image)
    }

    /// Find coordinates expressing `right` in the pivot columns. Returns
    /// one verified column of ratios for each right-hand side (column-major).
    pub(super) fn coordinates(
        &self,
        right: &[usize],
        run: &Run,
    ) -> Result<Option<Vec<Vec<Ratio>>>, Interrupt> {
        let rank = self.pivots.len();
        let width = right.len();
        let block = self.residues(right, run)?;
        let entry_bound = u128::from(
            self.original
                .iter()
                .map(|a| a.unsigned_abs())
                .max()
                .unwrap_or(0),
        );
        let prefix = self.pivots.iter().copied().eq(0..rank);
        let mut coordinates = Vec::with_capacity(width);
        for (j, &column) in right.iter().enumerate() {
            run.check()?;
            let Some(ratios) = (0..rank)
                .map(|i| reconstruct(block[i * width + j]))
                .collect::<Option<Vec<_>>>()
            else {
                return Ok(None);
            };
            if !self.verify_column(column, &ratios, entry_bound, prefix) {
                return Ok(None);
            }
            coordinates.push(ratios);
        }
        Ok(Some(coordinates))
    }

    pub(super) fn free_columns(&self) -> Vec<usize> {
        (0..self.columns)
            .filter(|column| self.pivots.binary_search(column).is_err())
            .collect()
    }

    /// Use the direction with smaller median L1 norm and try its shorter
    /// vectors first. Reordering is purely a heuristic for the size of the
    /// recovered coordinates, not a claim about exact rank.
    pub(super) fn short_basis(&self, run: &Run) -> Result<Self, Interrupt> {
        let w = self.columns;
        let h = self.original.len() / w;
        let mut row_order = Vec::with_capacity(h);
        let mut column_order: Vec<_> = (0..w).map(|j| (0u128, j)).collect();
        for (i, row) in self.original.chunks_exact(w).enumerate() {
            run.check()?;
            let mut norm = 0;
            for (&entry, (column_norm, _)) in row.iter().zip(&mut column_order) {
                let magnitude = u128::from(entry.unsigned_abs());
                norm += magnitude;
                *column_norm += magnitude;
            }
            row_order.push((norm, i));
        }
        row_order.sort_unstable();
        column_order.sort_unstable();
        let (data, rows, columns) = if row_order[h / 2].0 < column_order[w / 2].0 {
            let data = (0..w)
                .flat_map(|j| {
                    row_order
                        .iter()
                        .map(move |&(_, i)| self.original[i * w + j])
                })
                .collect();
            (data, w, h)
        } else {
            let data = self
                .original
                .chunks_exact(w)
                .flat_map(|row| column_order.iter().map(|&(_, j)| row[j]))
                .collect();
            (data, h, w)
        };
        Self::at_prime(data, rows, columns, columns, PRIME, run)
    }

    /// When the short lift is inconclusive, try a second image with the
    /// same profile. The rows used by the two images may differ: a genuine
    /// column relation has unique coordinates in either image. Acceptance
    /// still requires exact integer residuals on every original row.
    pub(super) fn certifies_span(&self, right: &[usize], run: &Run) -> Result<bool, Interrupt> {
        if self.coordinates(right, run)?.is_some() {
            return Ok(true);
        }
        let other = Self::at_prime(
            self.original.clone(),
            self.original.len() / self.columns,
            self.columns,
            self.columns,
            LARGEST_PRIME,
            run,
        )?;
        if self.pivots != other.pivots {
            return Ok(false);
        }
        let left = self.residues(right, run)?;
        let second = other.residues(right, run)?;
        let Some(ratios) = combine_images(self.prime, &left, other.prime, &second) else {
            return Ok(false);
        };
        let entry_bound = u128::from(
            self.original
                .iter()
                .map(|a| a.unsigned_abs())
                .max()
                .unwrap_or(0),
        );
        let rank = self.pivots.len();
        let prefix = self.pivots.iter().copied().eq(0..rank);
        for (j, &column) in right.iter().enumerate() {
            run.check()?;
            let coords: Vec<_> = ratios
                .iter()
                .skip(j)
                .step_by(right.len())
                .copied()
                .collect();
            if !self.verify_column(column, &coords, entry_bound, prefix) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Back substitution at the image's own prime.
    fn residues(&self, right: &[usize], run: &Run) -> Result<Vec<u64>, Interrupt> {
        let rank = self.pivots.len();
        let width = right.len();
        let mut block = Vec::with_capacity(rank * width);
        for row in self.entries.chunks_exact(self.columns).take(rank) {
            block.extend(right.iter().map(|&j| row[j]));
        }
        for i in (0..rank).rev() {
            run.check()?;
            let (above, lower) = block.split_at_mut(i * width);
            if width == 0 {
                break;
            }
            for (j, row) in above.chunks_exact_mut(width).enumerate() {
                let factor = self.entries[j * self.columns + self.pivots[i]];
                if factor != 0 {
                    subtract_scaled(row, &lower[..width], factor, self.prime);
                }
            }
        }
        Ok(block)
    }

    fn verify_column(
        &self,
        column: usize,
        ratios: &[Ratio],
        entry_bound: u128,
        prefix: bool,
    ) -> bool {
        let Some(scale) = ratios.iter().try_fold(1, |scale, ratio| {
            (scale / gcd(scale, ratio.denominator)).checked_mul(ratio.denominator)
        }) else {
            return false;
        };
        let weights: Vec<_> = ratios
            .iter()
            .map(|r| i128::from(r.numerator) * i128::from(scale / r.denominator))
            .collect();
        // Prove that all partial sums fit before entering the dot product.
        let Some(bound) = weights.iter().try_fold(scale as u128, |sum, weight| {
            sum.checked_add(weight.unsigned_abs())
        }) else {
            return false;
        };
        if !bound
            .checked_mul(entry_bound)
            .is_some_and(|b| b <= i128::MAX as u128)
        {
            return false;
        }
        // The same absolute-sum bound also permits a cheaper native dot
        // product on small coordinates. For a leading pivot block, both
        // operands are contiguous, giving the compiler a vectorizable loop.
        if bound * entry_bound <= i64::MAX as u128
            && let Some(weights) = weights
                .iter()
                .map(|&w| i64::try_from(w).ok())
                .collect::<Option<Vec<_>>>()
        {
            return self.original.chunks_exact(self.columns).all(|row| {
                let lhs = if prefix {
                    row[..weights.len()]
                        .iter()
                        .zip(&weights)
                        .map(|(&a, &w)| a * w)
                        .sum::<i64>()
                } else {
                    self.pivots
                        .iter()
                        .zip(&weights)
                        .map(|(&k, &w)| row[k] * w)
                        .sum()
                };
                lhs == row[column] * scale
            });
        }
        self.original.chunks_exact(self.columns).all(|row| {
            self.pivots
                .iter()
                .zip(&weights)
                .map(|(&k, &w)| i128::from(row[k]) * w)
                .sum::<i128>()
                == i128::from(row[column]) * i128::from(scale)
        })
    }
}

#[derive(Clone, Copy)]
pub(super) struct Ratio {
    pub(super) numerator: i64,
    pub(super) denominator: i64,
}

impl Ratio {
    pub(super) fn rational(self, run: &Run) -> Result<Rational, Error> {
        if self.denominator == 1 {
            Ok(Rational::from_integer(Integer::from_i64(self.numerator)))
        } else {
            Ok(Rational::new(
                Integer::from_i64(self.numerator),
                Integer::from_i64(self.denominator),
                run,
            )?)
        }
    }
}

pub(super) fn gcd(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn reconstruct(value: u64) -> Option<Ratio> {
    let value = value as i64;
    if value < HALF || value > PRIME as i64 - HALF {
        let numerator = if value < HALF {
            value
        } else {
            value - PRIME as i64
        };
        return Some(Ratio {
            numerator,
            denominator: 1,
        });
    }
    let (mut r0, mut r1) = (PRIME as i64, value);
    let (mut d0, mut d1) = (0, 1);
    while r1 >= HALF {
        let q = r0 / r1;
        (r0, r1) = (r1, r0 - q * r1);
        (d0, d1) = (d1, d0 - q * d1);
    }
    (d1.abs() < HALF && gcd(r1, d1.abs()) == 1).then(|| Ratio {
        numerator: r1 * d1.signum(),
        denominator: d1.abs(),
    })
}

/// For a nonsingular minor, combine two images to recover larger but
/// still word-sized ratios. `None` is a failed guess; the caller MUST
/// check the result on the original equations before using it.
pub(super) fn wide_coordinates(
    size: usize,
    width: usize,
    augmented: &[Integer],
    run: &Run,
) -> Result<Option<Vec<Ratio>>, Interrupt> {
    let Some(original) = augmented
        .iter()
        .map(Integer::to_i64)
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(None);
    };
    let primes = select_primes(3, |_| true, run)?;
    let right: Vec<_> = (size..size + width).collect();
    let mut images = Vec::new();
    for p in primes {
        let image = Image::at_prime(original.clone(), size, size, size + width, p, run)?;
        if image.pivots.len() == size {
            images.push((p, image.residues(&right, run)?));
            if images.len() == 2 {
                break;
            }
        }
    }
    let [(p, left), (q, right)] = images.as_slice() else {
        return Ok(None);
    };
    Ok(combine_images(*p, left, *q, right))
}

fn combine_images(p: u64, left: &[u64], q: u64, right: &[u64]) -> Option<Vec<Ratio>> {
    let modulus = Modulus::new(q).expect("a prime is a modulus");
    let inverse = Multiplier::new(modulus.inverse(p % q).expect("distinct primes"), q);
    let product = i128::from(p) * i128::from(q);
    left.iter()
        .zip(right)
        .map(|(&a, &b)| {
            let digit = inverse.apply(modulus.subtract(b, a % q), q);
            reconstruct_wide(i128::from(a) + i128::from(p) * i128::from(digit), product)
        })
        .collect()
}

// The Euclidean remainders keep r ≡ value · d (mod modulus). The
// recovered ratio is only a candidate: the caller verifies its equations.
fn reconstruct_wide(value: i128, modulus: i128) -> Option<Ratio> {
    let (mut r0, mut r1) = (modulus, value);
    let (mut d0, mut d1) = (0_i128, 1_i128);
    while r1 > i128::from(i64::MAX) {
        let q = r0 / r1;
        (r0, r1) = (r1, r0 - q * r1);
        (d0, d1) = (d1, d0 - q * d1);
    }
    let den = i64::try_from(d1.abs()).ok()?;
    let num = r1 as i64;
    (den != 0 && den < (1 << 61) && gcd(num, den) == 1).then(|| Ratio {
        numerator: num * d1.signum() as i64,
        denominator: den,
    })
}

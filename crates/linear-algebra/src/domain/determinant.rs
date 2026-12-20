//! Division-free determinant for small polynomial matrices that don't fit the
//! Bareiss key. A prefix minor is indexed by the set of columns it takes:
//! expand on its last row, sharing each smaller minor among its parents.
//! Unlike Berkowitz, this never builds unrelated characteristic coefficients.

use std::collections::{HashMap, hash_map::Entry};

use verin_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, Integer, Rational};

use super::read::include_denominators;
use super::read::{Reader, Terms};
use super::{CoefficientScale, Gaussian, ReadEntries, Wide, combine, rational_expression, scaled};

// The route is exponential in the number of columns, even for sparse inputs.
// Bound both the subset table and (before computing any minors) the number of
// monomial pairs it can visit. Larger cases use the general determinant path.
const MAX_SUBSETS: usize = 1 << 10;
const MAX_PRODUCTS: usize = 2_000_000;

type Polynomial = HashMap<u128, Gaussian>;

pub(super) fn wide(
    ctx: &Ctx<'_>,
    read: ReadEntries<'_, '_>,
    n: usize,
) -> Result<Option<Expr>, Error> {
    if n == 0 || n >= usize::BITS as usize || (1usize << n) > MAX_SUBSETS {
        return Ok(None);
    }
    let ReadEntries {
        reader,
        terms: entries,
    } = read;
    let Some(layout) = Layout::new(&entries, n, reader.variables.len()) else {
        return Ok(None);
    };
    let Some(work) = product_bounds(&entries, n) else {
        return Ok(None);
    };
    let mut scale = Integer::ONE;
    let mut polynomials = Vec::with_capacity(entries.len());
    for row in entries.chunks_exact(n) {
        let mut denominator = Integer::ONE;
        for term in row {
            include_denominators(&mut denominator, term, ctx)?;
        }
        scale = scale.multiply(&denominator, ctx.run())?;
        for terms in row {
            let mut encoded = Vec::with_capacity(terms.len());
            for (powers, (real, imaginary)) in terms {
                let key = powers
                    .iter()
                    .zip(&layout.positions)
                    .fold(0, |key, (&power, &shift)| {
                        key | (u128::from(power) << shift)
                    });
                encoded.push((
                    key,
                    Gaussian {
                        re: Wide::from_integer(&scaled(real, &denominator, ctx.run())?),
                        im: Wide::from_integer(&scaled(imaginary, &denominator, ctx.run())?),
                    },
                ));
            }
            polynomials.push(encoded);
        }
    }
    let result = minors(ctx, n, &polynomials, &work)?;
    Ok(Some(write(ctx, reader, layout, result, &scale)?))
}

/// Number of unreduced monomials at each subset, counted by the same
/// recurrence as the determinant but with the term counts and no signs.
fn product_bounds(entries: &[Terms], n: usize) -> Option<Vec<usize>> {
    let mut sizes = vec![0usize; 1 << n];
    sizes[0] = 1;
    let mut work = 0usize;
    for subset in 1..sizes.len() {
        let row = subset.count_ones() as usize - 1;
        let mut terms = 0usize;
        for (column, bit) in columns(subset) {
            terms = terms.saturating_add(
                sizes[subset ^ bit].saturating_mul(entries[row * n + column].len()),
            );
        }
        work = work.saturating_add(terms);
        if work > MAX_PRODUCTS {
            return None;
        }
        sizes[subset] = terms;
    }
    Some(sizes)
}

fn columns(mut subset: usize) -> impl Iterator<Item = (usize, usize)> {
    std::iter::from_fn(move || {
        if subset == 0 {
            return None;
        }
        let column = subset.trailing_zeros() as usize;
        let bit = 1 << column;
        subset ^= bit;
        Some((column, bit))
    })
}

fn minors(
    ctx: &Ctx<'_>,
    n: usize,
    entries: &[Vec<(u128, Gaussian)>],
    work: &[usize],
) -> Result<Polynomial, Error> {
    let mut previous = vec![Polynomial::new(); work.len()];
    previous[0].insert(0, Gaussian::ONE);
    for size in 1..=n {
        let row = (size - 1) * n;
        let mut current = vec![Polynomial::new(); work.len()];
        for (subset, minor) in current.iter_mut().enumerate() {
            if subset.count_ones() as usize != size || work[subset] == 0 {
                continue;
            }
            ctx.check()?;
            // The preflight counts unreduced terms, not distinct monomials.
            // Avoid allocating at that upper bound when many terms can cancel.
            minor.reserve(work[subset].min(256));
            for (index, (column, bit)) in columns(subset).enumerate() {
                let negative = (size + index).is_multiple_of(2);
                for (factor_key, factor) in &entries[row + column] {
                    for (key, coefficient) in &previous[subset ^ bit] {
                        ctx.check()?;
                        let mut product = coefficient.multiply(factor, ctx.run())?;
                        if negative {
                            product = product.negate();
                        }
                        match minor.entry(key + factor_key) {
                            Entry::Vacant(entry) => {
                                entry.insert(product);
                            }
                            Entry::Occupied(mut entry) => {
                                let combined = entry.get().add(&product);
                                if combined.is_zero() {
                                    entry.remove();
                                } else {
                                    *entry.get_mut() = combined;
                                }
                            }
                        }
                    }
                }
            }
        }
        previous = current;
    }
    Ok(previous.pop().unwrap_or_default())
}

/// Each monomial in a minor takes at most one entry per row and per column.
/// The field bounds therefore cover every sum of keys below, without carries.
struct Layout {
    positions: Vec<u32>,
    widths: Vec<u32>,
    variable_at_bit: [usize; 128],
}

impl Layout {
    fn new(entries: &[Terms], n: usize, variables: usize) -> Option<Self> {
        let mut layout = Self {
            positions: Vec::with_capacity(variables),
            widths: Vec::with_capacity(variables),
            variable_at_bit: [0; 128],
        };
        let mut shift = 0;
        for variable in 0..variables {
            let bound = super::minor_degree(entries, n, n, variable);
            let width = (u64::BITS - bound.leading_zeros()).max(1);
            if shift + width > u128::BITS {
                return None;
            }
            layout.positions.push(shift);
            layout.widths.push(width);
            layout.variable_at_bit[shift as usize..(shift + width) as usize].fill(variable);
            shift += width;
        }
        Some(layout)
    }

    fn factors(&self, mut key: u128) -> impl Iterator<Item = (usize, u64)> + '_ {
        std::iter::from_fn(move || {
            if key == 0 {
                return None;
            }
            let variable = self.variable_at_bit[key.trailing_zeros() as usize];
            let shift = self.positions[variable];
            let mask = (1u128 << self.widths[variable]) - 1;
            let exponent = ((key >> shift) & mask) as u64;
            key &= !(mask << shift);
            Some((variable, exponent))
        })
    }
}

fn write(
    ctx: &Ctx<'_>,
    reader: Reader<'_, '_>,
    layout: Layout,
    polynomial: Polynomial,
    denominator: &Integer,
) -> Result<Expr, Error> {
    let scale = CoefficientScale::new(denominator);
    let mut terms = Vec::with_capacity(polynomial.len());
    let mut factors = Vec::new();
    let mut ordered: Vec<_> = polynomial.into_iter().collect();
    ordered.sort_unstable_by_key(|(key, _)| *key);
    for (key, coefficient) in ordered {
        ctx.check()?;
        for (part, imaginary) in [(&coefficient.re, false), (&coefficient.im, true)] {
            if part.is_zero() {
                continue;
            }
            factors.clear();
            let value = scale.apply(part.to_integer(), ctx.run())?;
            if value != Rational::ONE {
                factors.push(rational_expression(ctx, value)?);
            }
            if imaginary {
                // Only input containing i can produce an imaginary coefficient.
                factors.push(reader.imaginary.ok_or_else(|| {
                    Error::new(
                        ErrorKind::Internal,
                        "determinant produced an imaginary coefficient without an imaginary entry",
                    )
                })?);
            }
            for (variable, exponent) in layout.factors(key) {
                let base = reader.variables[variable];
                factors.push(if exponent == 1 {
                    base
                } else {
                    ctx.power(base, ctx.integer(Integer::from_u64(exponent))?)?
                });
            }
            terms.push(combine(ctx, BuiltinFunction::Multiply, &factors, 1)?);
        }
    }
    combine(ctx, BuiltinFunction::Add, &terms, 0)
}

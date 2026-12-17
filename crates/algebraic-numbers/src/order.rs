//! Root order across the irreducible factors of a polynomial, roots
//! counted with multiplicity.

use std::cmp::Ordering;

use cedar_kernel::{Ctx, Error, Rational};
use cedar_polynomials::{IntegerPolynomial, RootLocation, compare_roots};

use crate::{cache, polynomial_error};

/// One root of a factor.
pub(crate) struct FactorRoot {
    /// Index into the factor list.
    pub(crate) factor: usize,
    /// The root's index among its factor's roots.
    pub(crate) index: usize,
}

/// The distinct roots of a factored polynomial in root order.
pub(crate) struct RootOrder {
    /// Every root, repeated by its factor's multiplicity.
    pub(crate) roots: Vec<FactorRoot>,
    /// `(factor, index, location)` of each distinct root, the locations as
    /// refined by the comparisons (consecutive ones separated, except for
    /// ties of equal real parts).
    pub(crate) distinct: Vec<(usize, usize, RootLocation)>,
}

/// The roots of `Π factors[j].0^factors[j].1` in root order, each repeated
/// by its factor's multiplicity. Roots of distinct irreducible factors are
/// distinct, so every comparison terminates.
pub(crate) fn ordered_roots(
    ctx: &Ctx<'_>,
    factors: &[(IntegerPolynomial, usize)],
) -> Result<RootOrder, Error> {
    let mut entries: Vec<(usize, usize, RootLocation)> = Vec::new();
    for (factor, (polynomial, _)) in factors.iter().enumerate() {
        let isolation = cache::isolation(ctx, polynomial)?;
        for index in 0..isolation.len() {
            if let Some(location) = isolation.location(index) {
                // Compare conjugate pairs just once, in the upper half-plane.
                if matches!(&location, RootLocation::Complex(b) if b.imaginary_upper < Rational::ZERO)
                {
                    continue;
                }
                entries.push((factor, index, location));
            }
        }
    }
    let mut sorted: Vec<(usize, usize, RootLocation)> = Vec::with_capacity(entries.len());
    for mut entry in entries {
        let mut position = sorted.len();
        while position > 0 {
            let previous = &mut sorted[position - 1];
            let ordering = if previous.0 == entry.0 {
                previous.1.cmp(&entry.1)
            } else {
                compare(
                    ctx,
                    &factors[previous.0].0,
                    &mut previous.2,
                    &factors[entry.0].0,
                    &mut entry.2,
                )?
            };
            if ordering == Ordering::Less {
                break;
            }
            position -= 1;
        }
        sorted.insert(position, entry);
    }
    let mut distinct = Vec::new();
    for (factor, index, location) in sorted {
        if let RootLocation::Complex(b) = &location {
            distinct.push((factor, index - 1, RootLocation::Complex(b.conjugate())));
        }
        distinct.push((factor, index, location));
    }
    let mut roots = Vec::new();
    for &(factor, index, _) in &distinct {
        for _ in 0..factors[factor].1 {
            roots.push(FactorRoot { factor, index });
        }
    }
    Ok(RootOrder { roots, distinct })
}

/// Between small factors try a single Newton refinement followed by the
/// unordered pair-sum test, avoiding repeated line tests and resultants.
fn compare(
    ctx: &Ctx<'_>,
    p: &IntegerPolynomial,
    a: &mut RootLocation,
    q: &IntegerPolynomial,
    b: &mut RootLocation,
) -> Result<Ordering, Error> {
    if let (RootLocation::Complex(x), RootLocation::Complex(y)) = (&mut *a, &mut *b)
        && x.real_lower < y.real_upper
        && y.real_lower < x.real_upper
        && p.degree() <= Some(8)
        && q.degree() <= Some(8)
    {
        *x = p
            .refine_complex_root(x, 20, ctx.run())
            .map_err(polynomial_error)?;
        *y = q
            .refine_complex_root(y, 20, ctx.run())
            .map_err(polynomial_error)?;
        if x.real_lower < y.real_upper
            && y.real_lower < x.real_upper
            && (x.imaginary_upper <= y.imaginary_lower || y.imaginary_upper <= x.imaginary_lower)
            && cedar_checking::checkers::roots::ties::equal(ctx, p, x, q, y)?
        {
            return Ok(x.imaginary_lower.cmp(&y.imaginary_lower));
        }
    }
    compare_roots(p, a, q, b, ctx.run()).map_err(polynomial_error)
}

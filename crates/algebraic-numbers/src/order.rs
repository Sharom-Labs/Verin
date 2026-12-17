//! Root order across the irreducible factors of a polynomial, roots
//! counted with multiplicity.

use std::cmp::Ordering;

use cedar_kernel::{Ctx, Error};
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
                compare_roots(
                    &factors[previous.0].0,
                    &mut previous.2,
                    &factors[entry.0].0,
                    &mut entry.2,
                    ctx.run(),
                )
                .map_err(polynomial_error)?
            };
            if ordering == Ordering::Less {
                break;
            }
            position -= 1;
        }
        sorted.insert(position, entry);
    }
    let mut roots = Vec::new();
    for &(factor, index, _) in &sorted {
        for _ in 0..factors[factor].1 {
            roots.push(FactorRoot { factor, index });
        }
    }
    Ok(RootOrder {
        roots,
        distinct: sorted,
    })
}

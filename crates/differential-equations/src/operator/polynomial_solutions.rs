//! The polynomial solutions of `L y = Σ cⱼ gⱼ` with constants `cⱼ`.

use verin_kernel::Error;

use super::local::falling_factorial;
use super::{Operator, clear_denominators};
use crate::field::{ConstantField, Field, Fraction, FunctionField, integer_roots};
use crate::linear_algebra;
use crate::polynomial::{self, Polynomial};

/// The highest degree for which undetermined coefficients are solved.
pub const DEGREE: i64 = 400;

/// Every pair `(y, c)` with `L y = Σ cⱼ gⱼ`.
#[derive(Clone, Debug)]
pub struct PolynomialSolutions<E> {
    /// A basis of the pairs, as a vector space over the constants.
    pub basis: Vec<(Polynomial<E>, Vec<E>)>,
    /// A solution could have a degree above [`DEGREE`]; the basis then
    /// covers only those below it.
    pub truncated: bool,
}

/// A bound for the degree of a solution: an exponent at infinity, or the
/// degree that reaches the right sides; `None` when there is none.
fn degree_bound<K: ConstantField>(
    k: &K,
    coefficients: &[Polynomial<K::Element>],
    right_degree: Option<i64>,
) -> Result<Option<i64>, Error> {
    let drop = coefficients
        .iter()
        .enumerate()
        .filter_map(|(order, a)| Some(a.degree()? as i64 - order as i64))
        .max()
        .ok_or_else(|| crate::internal("the zero operator has no degree bound"))?;
    let mut indicial = Polynomial::zero();
    for (order, a) in coefficients.iter().enumerate() {
        if a.degree().map(|degree| degree as i64 - order as i64) == Some(drop) {
            let term =
                polynomial::scale(k, &falling_factorial(k, order)?, &a.leading_coefficient(k))?;
            indicial = polynomial::add(k, &indicial, &term)?;
        }
    }
    let own = integer_roots(k, &indicial)?
        .into_iter()
        .filter(|root| *root >= 0)
        .max();
    let reached = right_degree
        .map(|degree| degree - drop)
        .filter(|degree| *degree >= 0);
    Ok(own.max(reached))
}

/// The polynomial solutions, those of degree at most `limit` if given.
pub fn polynomial_solutions<K: ConstantField>(
    f: &FunctionField<'_, K>,
    operator: &Operator<K::Element>,
    right: &[Fraction<K::Element>],
    limit: Option<i64>,
) -> Result<PolynomialSolutions<K::Element>, Error> {
    let k = f.constants;
    let (coefficients, multiplier) = clear_denominators(f, operator)?;
    let right = right
        .iter()
        .map(|g| f.multiply(&multiplier, g))
        .collect::<Result<Vec<_>, _>>()?;
    let right_degree = right
        .iter()
        .filter(|g| !f.is_zero(g))
        .map(|g| g.numerator.degree_or_zero() as i64 - g.denominator.degree_or_zero() as i64)
        .max();
    let bound = degree_bound(k, &coefficients, right_degree)?;
    let bound = match limit {
        Some(limit) => bound.map(|bound| bound.min(limit)),
        None => bound,
    };
    let truncated = bound.is_some_and(|bound| bound > DEGREE);
    // Without a possible degree only y = 0 is left, which can still have
    // constants with Σ cⱼ gⱼ = 0.
    let unknowns = bound.map_or(0, |bound| bound.clamp(-1, DEGREE) + 1) as usize;

    // The columns are L(xⁿ) and -gⱼ, all over the denominator of the gⱼ.
    let mut common = Polynomial::constant(k, k.one());
    for g in &right {
        common = polynomial::least_common_multiple(k, &common, &g.denominator)?;
    }
    let mut columns = Vec::with_capacity(unknowns + right.len());
    for power in 0..unknowns {
        k.check()?;
        let mut derivative = Polynomial::monomial(k, k.one(), power);
        let mut image = Polynomial::zero();
        for a in &coefficients {
            image = polynomial::add(k, &image, &polynomial::multiply(k, a, &derivative)?)?;
            derivative = polynomial::derivative(k, &derivative)?;
        }
        columns.push(polynomial::multiply(k, &image, &common)?);
    }
    for g in &right {
        let (scale, _) = polynomial::divide_with_remainder(k, &common, &g.denominator)?;
        let column = polynomial::multiply(k, &g.numerator, &scale)?;
        columns.push(polynomial::negate(k, &column)?);
    }
    let height = columns
        .iter()
        .map(|column| column.coefficients().len())
        .max()
        .unwrap_or(0);
    let rows = (0..height)
        .map(|power| {
            columns
                .iter()
                .map(|column| column.coefficient(k, power))
                .collect()
        })
        .collect();
    let mut basis = Vec::new();
    for vector in linear_algebra::null_space(k, rows, columns.len())? {
        let (own, constants) = vector.split_at(unknowns);
        basis.push((Polynomial::new(k, own.to_vec()), constants.to_vec()));
    }
    Ok(PolynomialSolutions { basis, truncated })
}

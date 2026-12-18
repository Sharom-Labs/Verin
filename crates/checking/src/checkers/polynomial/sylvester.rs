//! Extracted Sylvester determinants over Gaussian polynomials and over
//! Gaussian rationals. Use the smaller point core for constant inputs or
//! when sampling after exact replay declines.

use verin_kernel::{Ctx, Error};
use verin_polynomials::PolynomialError;

use super::super::gaussian::Gaussian;
use super::arithmetic::Polynomial;
use super::identity::CertificatePolynomials;
use crate::core::bareiss;
use crate::core::identity::GaussianPolynomial;
use crate::core::reading::ReadingAlgebra;
use crate::core::{
    matrix::PointMatrix,
    sylvester::{self, LastColumn},
};

/// Exact determinants of larger matrices are left to sample points.
const MAXIMUM_EXACT_SIZE: usize = 16;

/// A Sylvester determinant over Gaussian coefficient data.
pub(crate) fn point_determinant(
    f: Vec<Gaussian>,
    g: Vec<Gaussian>,
    j: usize,
    x: Gaussian,
    ctx: &Ctx<'_>,
) -> Result<Option<Gaussian>, Error> {
    Ok(sylvester::determinant(
        &column(f),
        &column(g),
        j,
        LastColumn::At(x),
        ctx.run(),
    )?)
}

fn column(entries: Vec<Gaussian>) -> PointMatrix {
    PointMatrix {
        rows: entries.len(),
        columns: 1,
        entries,
    }
}

/// Lower coefficient polynomials only when they are all constants.
pub(crate) fn gaussian_coefficients(p: &[Polynomial]) -> Option<Vec<Gaussian>> {
    p.iter().map(Polynomial::constant_value).collect()
}

/// When every coefficient is a Gaussian constant we can use the proved
/// determinant directly, without symbolic elimination. The matrix bound
/// keeps exact replay small; larger cases keep their pointwise fallback.
fn constant_subresultant(
    f: &[Polynomial],
    g: &[Polynomial],
    j: usize,
    ctx: &Ctx<'_>,
) -> Result<Option<Vec<Gaussian>>, Error> {
    debug_assert!(!f.is_empty() && !g.is_empty());
    if f.len() + g.len() - 2 - 2 * j > MAXIMUM_EXACT_SIZE {
        return Ok(None);
    }
    let (Some(f), Some(g)) = (gaussian_coefficients(f), gaussian_coefficients(g)) else {
        return Ok(None);
    };
    let (f, g) = (column(f), column(g));
    let mut result = Vec::with_capacity(j + 1);
    for k in 0..=j {
        let Some(value) = sylvester::determinant(&f, &g, j, LastColumn::Coefficient(k), ctx.run())?
        else {
            return Ok(None);
        };
        result.push(value);
    }
    Ok(Some(result))
}

fn constant_resultant(
    f: &[Polynomial],
    g: &[Polynomial],
    ctx: &Ctx<'_>,
) -> Result<Option<Gaussian>, Error> {
    if f.is_empty() || g.is_empty() {
        // The extracted zero-input convention depends only on the empty
        // input. No coefficients of the other input enter this determinant.
        return point_determinant(Vec::new(), Vec::new(), 0, Gaussian::ZERO, ctx);
    }
    Ok(constant_subresultant(f, g, 0, ctx)?.and_then(|mut entries| entries.pop()))
}

/// Exact when the bounded polynomial checker succeeds. A failed division
/// or size limit declines exact evidence, but interruption is propagated.
fn bounded<T>(result: Result<T, PolynomialError>) -> Result<Option<T>, Error> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(PolynomialError::Interrupted(i)) => Err(i.into()),
        Err(_) => Ok(None),
    }
}

/// The resultant and every coefficient of a subresultant use the same
/// ring, including the structural zeros and the empty determinant's unit.
struct Symbolic {
    left: usize,
    coefficients: Vec<GaussianPolynomial>,
    zero: GaussianPolynomial,
    one: GaussianPolynomial,
}

impl Symbolic {
    fn new(
        f: &[Polynomial],
        g: &[Polynomial],
        width: usize,
        ctx: &Ctx<'_>,
    ) -> Result<Option<Self>, Error> {
        let ring = CertificatePolynomials(width);
        let mut coefficients = Vec::with_capacity(f.len() + g.len());
        for p in f.iter().chain(g) {
            let Some(p) = ring.pack(ctx, p)? else {
                return Ok(None);
            };
            coefficients.push(p);
        }
        Ok(Some(Self {
            left: f.len(),
            coefficients,
            zero: ring.constant(Gaussian::ZERO),
            one: ring.constant(Gaussian::ONE),
        }))
    }

    fn coefficient(
        &self,
        j: usize,
        power: usize,
        ctx: &Ctx<'_>,
    ) -> Result<Option<bareiss::Signed>, Error> {
        let (f, g) = self.coefficients.split_at(self.left);
        Ok(bounded(bareiss::sylvester(
            f,
            g,
            j,
            power,
            &self.zero,
            &self.one,
            ctx.run(),
        ))?
        .flatten())
    }
}

fn unpack(width: usize, value: bareiss::Signed) -> Option<Polynomial> {
    let p = Polynomial::from_pair(width, value.magnitude)?;
    Some(if value.negative { p.negate() } else { p })
}

pub(crate) fn exact_subresultant(
    f: &[Polynomial],
    g: &[Polynomial],
    j: usize,
    width: usize,
    ctx: &Ctx<'_>,
) -> Result<Option<Vec<Polynomial>>, Error> {
    if f.is_empty() || g.is_empty() || f.len() + g.len() - 2 - 2 * j > MAXIMUM_EXACT_SIZE {
        return Ok(None);
    }
    if let Some(values) = constant_subresultant(f, g, j, ctx)? {
        return Ok(Some(
            values
                .into_iter()
                .map(|v| Polynomial::constant(width, v))
                .collect(),
        ));
    }
    let Some(packed) = Symbolic::new(f, g, width, ctx)? else {
        return Ok(None);
    };
    let mut coefficients = Vec::with_capacity(j + 1);
    for power in 0..=j {
        let Some(p) = packed
            .coefficient(j, power, ctx)?
            .and_then(|v| unpack(width, v))
        else {
            return Ok(None);
        };
        coefficients.push(p);
    }
    Ok(Some(coefficients))
}

pub(crate) fn exact_resultant(
    f: &[Polynomial],
    g: &[Polynomial],
    width: usize,
    ctx: &Ctx<'_>,
) -> Result<Option<Polynomial>, Error> {
    if f.is_empty() || g.is_empty() {
        return Ok(constant_resultant(f, g, ctx)?.map(|v| Polynomial::constant(width, v)));
    }
    Ok(exact_subresultant(f, g, 0, width, ctx)?.and_then(|mut values| values.pop()))
}

pub(crate) fn exact_discriminant(
    f: &[Polynomial],
    derivative: &[Polynomial],
    leading: &Polynomial,
    degree: usize,
    width: usize,
    ctx: &Ctx<'_>,
) -> Result<Option<Polynomial>, Error> {
    if let Some(leader) = leading.constant_value()
        && let Some(value) = constant_resultant(f, derivative, ctx)?
    {
        return Ok(
            sylvester::discriminant_value(&value, &leader, degree, ctx.run())?
                .map(|v| Polynomial::constant(width, v)),
        );
    }
    if degree > MAXIMUM_EXACT_SIZE.div_ceil(2) {
        return Ok(None);
    }
    let Some(packed) = Symbolic::new(f, derivative, width, ctx)? else {
        return Ok(None);
    };
    let Some(det) = packed.coefficient(0, 0, ctx)? else {
        return Ok(None);
    };
    let leader = &packed.coefficients[degree];
    Ok(
        bounded(bareiss::discriminant_value(&det, leader, degree, ctx.run()))?
            .flatten()
            .and_then(|v| unpack(width, v)),
    )
}

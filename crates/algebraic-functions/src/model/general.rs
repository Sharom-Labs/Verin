//! Several roots, nested roots, and functions given by any equations: an
//! order from the monomials, its integral closure, and a basis of that which
//! is normal at infinity.
//!
//! No primitive element is needed: the integral closure is computed from any
//! order, and the monomials in the given functions, scaled, span one.

use verin_arithmetic::Rational;

use super::coordinate::{in_new, in_original, is_regular_at, next_candidate};
use super::{AlgebraicIntegrand, BasisInMonomials, Model, Preparation};
use crate::algebra::{Algebra, Extension, over_common_denominator};
use crate::derivation::BasisDerivatives;
use crate::error::{Error, Result};
use crate::field::{Field, RationalField};
use crate::fraction::Fraction;
use crate::function_field::FunctionField;
use crate::integral_basis::{self, Basis};
use crate::lattice;
use crate::linear;
use crate::outcome::IncompleteReason;
use crate::polynomial::{self, Polynomial};

type Rationals = Vec<Fraction<Rational>>;

pub(super) fn prepare<'r>(
    k: RationalField<'r>,
    integrand: &AlgebraicIntegrand,
) -> Result<Preparation<'r>> {
    let original = Algebra::new(&k, &integrand.extensions)?;
    let scaling = clearing_factors(&k, &integrand.extensions)?;
    let plane = first_regular(&k, integrand, &scaling, original.dimension())?;
    let Plane { center, order, .. } = &plane;
    let basis = integral_basis::integral_closure(order)?;
    // At infinity the monomials times t^(−shift) are an integral basis, as
    // the discriminant does not vanish there. So the degree of an element is
    // max (deg coordinate + shift), and a basis reduced for it is normal.
    let mut reduced = lattice::reduce_at_infinity(&k, basis.columns, order.infinity_degrees())?;
    reduced.sort_by_key(|element| element.degree);
    let below = basis.denominator.degree_or_zero() as i64;
    let degrees: Vec<i64> = reduced
        .iter()
        .map(|element| element.degree - below)
        .collect();
    // The functions without poles: one dimension for each component.
    let components = degrees.iter().filter(|&&degree| degree == 0).count();
    if components != 1 {
        return Ok(Preparation::Incomplete(
            IncompleteReason::CurveNotIrreducible { components },
        ));
    }
    let mut columns: Vec<_> = reduced.into_iter().map(|element| element.column).collect();
    // The one without poles is a constant; make it 1.
    columns[0] = order.polynomial_coordinates(&basis.denominator);
    let basis = Basis {
        columns,
        denominator: basis.denominator,
    };
    let field = integral_basis::rebased(order, &basis, degrees)?;
    let coordinates = ToBasis::new(&k, &basis)?;
    let derivatives = basis_derivatives(&k, &plane.algebra, &basis, &coordinates)?;
    // Σ c e dx = −Σ c e dt/t².
    let t = Polynomial::monomial(&k, Rational::ONE, 1);
    let differential = Fraction::new(
        &k,
        Polynomial::constant(&k, k.integer(-1)?),
        polynomial::multiply(&k, &t, &t)?,
    )?;
    let mut in_plane: Rationals = Vec::with_capacity(original.dimension());
    for (index, c) in integrand.coefficients.iter().enumerate() {
        if index == 0 || c.is_zero() {
            in_plane.push(Fraction::zero(&k));
            continue;
        }
        let scale = monomial(&k, &plane.scaling, &integrand.extensions, index)?;
        in_plane.push(
            in_new(&k, c, center)?
                .multiply(&differential, &k)?
                .multiply(&scale.inverse(&k)?, &k)?,
        );
    }
    let (numerators, denominator) =
        over_common_denominator(&k, &coordinates.apply(&k, &in_plane)?)?;
    let element = field.element(numerators, denominator)?;
    if field
        .degree_at_infinity(&element)
        .is_some_and(|order| order > -2)
    {
        return Err(Error::Internal("a regular point became a pole"));
    }
    let entries = in_monomials(&k, &plane, &integrand.extensions, &basis)?;
    Ok(Preparation::Ready(Box::new(Model {
        field,
        derivatives,
        integrand: element,
        center: Some(plane.center),
        basis: BasisInMonomials {
            entries,
            dimension: original.dimension(),
        },
    })))
}

/// The value at the monomial `index` of the multiplicative map that takes
/// the functions to `values`.
fn monomial(
    k: &RationalField<'_>,
    values: &[Fraction<Rational>],
    extensions: &[Extension<Rational>],
    mut index: usize,
) -> Result<Fraction<Rational>> {
    let mut product = Fraction::from_polynomial(k, Polynomial::one(k));
    for (value, extension) in values.iter().zip(extensions) {
        let power = value.power(index % extension.degree, k)?;
        product = product.multiply(&power, k)?;
        index /= extension.degree;
    }
    Ok(product)
}

/// Polynomials `dᵢ` for which the `dᵢ yᵢ` satisfy monic equations with
/// polynomial coefficients over the monomials of the ones before.
fn clearing_factors(
    k: &RationalField<'_>,
    extensions: &[Extension<Rational>],
) -> Result<Rationals> {
    let mut factors: Rationals = Vec::with_capacity(extensions.len());
    for extension in extensions {
        let below = extension.power.len() / extension.degree;
        let mut common = Polynomial::one(k);
        // (d y)ⁿ = Σ dⁿ c e yʲ = Σ d^(n−j) c/d_e · (d_e e) (d y)ʲ with
        // n − j ≥ 1.
        for (index, c) in extension.power.iter().enumerate() {
            if c.is_zero() {
                continue;
            }
            let scale = monomial(k, &factors, extensions, index % below)?;
            let rescaled = c.multiply(&scale.inverse(k)?, k)?;
            common = polynomial::least_common_multiple(k, &common, rescaled.denominator())?;
        }
        factors.push(Fraction::from_polynomial(k, common));
    }
    Ok(factors)
}

/// The functions `Yᵢ = λᵢ yᵢ` in the coordinate `t = 1/(x − a)`.
struct Plane<'r> {
    center: Rational,
    /// The `λᵢ`, as functions of `t`: `dᵢ(a + 1/t) t^(eᵢ)`.
    scaling: Rationals,
    /// The same as functions of `x`.
    original_scaling: Rationals,
    algebra: Algebra<Rational>,
    /// The monomials in the `Yᵢ`, with `Σ eᵢ · exponent` as degrees at
    /// infinity.
    order: FunctionField<RationalField<'r>>,
}

/// The plane model at the first center that is no pole of a coefficient and
/// over which the scaled monomials are an integral basis. All but finitely
/// many points are: the algebra's discriminant is not zero, as its
/// equations have no repeated roots.
fn first_regular<'r>(
    k: &RationalField<'r>,
    integrand: &AlgebraicIntegrand,
    clearing: &[Fraction<Rational>],
    dimension: usize,
) -> Result<Plane<'r>> {
    let mut candidate = 0;
    loop {
        k.run().check()?;
        let center = k.integer(candidate)?;
        candidate = next_candidate(candidate);
        let mut regular = true;
        for d in clearing {
            regular &= !polynomial::evaluate(k, d.numerator(), &center)?.is_zero();
        }
        for c in &integrand.coefficients {
            regular &= is_regular_at(k, c, &center)?;
        }
        if !regular {
            continue;
        }
        let plane = plane_at(k, &integrand.extensions, clearing, center, dimension)?;
        // The discriminant of the monomials in x at a is, up to a constant,
        // the coefficient of t^(2 Σ shifts) in the one in t.
        let discriminant = plane.order.discriminant()?;
        let shifts: i64 = plane.order.infinity_degrees().iter().sum();
        if discriminant.degree().map(|degree| degree as i64) == Some(2 * shifts) {
            return Ok(plane);
        }
    }
}

fn plane_at<'r>(
    k: &RationalField<'r>,
    extensions: &[Extension<Rational>],
    clearing: &[Fraction<Rational>],
    center: Rational,
    dimension: usize,
) -> Result<Plane<'r>> {
    let mut scaling: Rationals = Vec::with_capacity(extensions.len());
    let mut original_scaling: Rationals = Vec::with_capacity(extensions.len());
    let mut twists: Vec<usize> = Vec::with_capacity(extensions.len());
    let mut scaled = Vec::with_capacity(extensions.len());
    for (extension, d) in extensions.iter().zip(clearing) {
        let n = extension.degree;
        let below = extension.power.len() / n;
        let base = in_new(k, d, &center)?;
        // First without t^e: each coefficient is a polynomial in 1/t.
        let mut entries = Vec::with_capacity(extension.power.len());
        let mut twist = 0;
        for (index, c) in extension.power.iter().enumerate() {
            let (lower, j) = (index % below, index / below);
            let scale = monomial(k, &scaling, extensions, lower)?;
            let entry = in_new(k, c, &center)?
                .multiply(&base.power(n - j, k)?, k)?
                .multiply(&scale.inverse(k)?, k)?;
            twist = twist.max(entry.denominator().degree_or_zero().div_ceil(n - j));
            entries.push(entry);
        }
        let mut power = Vec::with_capacity(entries.len());
        for (index, entry) in entries.iter().enumerate() {
            let raised = Polynomial::monomial(k, Rational::ONE, twist * (n - index / below));
            let entry = entry.multiply(&Fraction::from_polynomial(k, raised), k)?;
            if !entry.denominator().is_constant() {
                return Err(Error::Internal("a scaled equation is not integral"));
            }
            power.push(entry);
        }
        scaled.push(Extension { degree: n, power });
        let raised = Polynomial::monomial(k, Rational::ONE, twist);
        scaling.push(base.multiply(&Fraction::from_polynomial(k, raised.clone()), k)?);
        original_scaling.push(d.multiply(&in_original(k, &raised, Some(&center))?, k)?);
        twists.push(twist);
    }
    let algebra = Algebra::new(k, &scaled)?;
    let mut products = Vec::with_capacity(dimension);
    for row in algebra.products() {
        let mut polynomials = Vec::with_capacity(dimension);
        for product in row {
            polynomials.push(product.iter().map(|c| c.numerator().clone()).collect());
        }
        products.push(polynomials);
    }
    let shifts = (0..dimension)
        .map(|mut index| {
            let mut shift = 0;
            for (extension, twist) in extensions.iter().zip(&twists) {
                shift += twist * (index % extension.degree);
                index /= extension.degree;
            }
            shift as i64
        })
        .collect();
    Ok(Plane {
        center,
        scaling,
        original_scaling,
        algebra,
        order: FunctionField::new(*k, products, shifts)?,
    })
}

/// From coordinates in the monomials to coordinates in a basis.
struct ToBasis {
    inverse: linear::Inverse<Rational>,
    /// The basis' denominator.
    denominator: Polynomial<Rational>,
}

impl ToBasis {
    fn new(k: &RationalField<'_>, basis: &Basis<Rational>) -> Result<Self> {
        Ok(ToBasis {
            inverse: linear::inverse(k, &linear::transpose(&basis.columns))?
                .ok_or(Error::Internal("a basis is linearly dependent"))?,
            denominator: basis.denominator.clone(),
        })
    }

    fn apply(&self, k: &RationalField<'_>, values: &[Fraction<Rational>]) -> Result<Rationals> {
        let (numerators, common) = over_common_denominator(k, values)?;
        let below = polynomial::multiply(k, &self.inverse.determinant, &common)?;
        let image = integral_basis::apply(k, &self.inverse.columns, &numerators)?;
        let mut result = Vec::with_capacity(image.len());
        for entry in image {
            let above = polynomial::multiply(k, &entry, &self.denominator)?;
            result.push(Fraction::new(k, above, below.clone())?);
        }
        Ok(result)
    }
}

/// The basis element in the monomials, with fractions as coefficients.
fn with_denominator(
    k: &RationalField<'_>,
    basis: &Basis<Rational>,
    column: &[Polynomial<Rational>],
) -> Result<Rationals> {
    column
        .iter()
        .map(|entry| Fraction::new(k, entry.clone(), basis.denominator.clone()))
        .collect()
}

fn basis_derivatives(
    k: &RationalField<'_>,
    algebra: &Algebra<Rational>,
    basis: &Basis<Rational>,
    coordinates: &ToBasis,
) -> Result<BasisDerivatives<Rational>> {
    let mut all = Vec::with_capacity(basis.columns.len() * basis.columns.len());
    for column in &basis.columns {
        let derivative = algebra.derivative(k, &with_denominator(k, basis, column)?)?;
        all.extend(coordinates.apply(k, &derivative)?);
    }
    let (numerators, denominator) = over_common_denominator(k, &all)?;
    Ok(BasisDerivatives::new(
        numerators
            .chunks(basis.columns.len())
            .map(<[_]>::to_vec)
            .collect(),
        denominator,
    ))
}

/// The basis in the input's monomials, in the input's coordinate.
fn in_monomials(
    k: &RationalField<'_>,
    plane: &Plane<'_>,
    extensions: &[Extension<Rational>],
    basis: &Basis<Rational>,
) -> Result<Vec<Vec<(usize, Fraction<Rational>)>>> {
    let center = Some(&plane.center);
    let below = in_original(k, &basis.denominator, center)?.inverse(k)?;
    let mut result = Vec::with_capacity(basis.columns.len());
    for column in &basis.columns {
        let mut entries = Vec::new();
        for (index, entry) in column.iter().enumerate() {
            if entry.is_zero() {
                continue;
            }
            let scale = monomial(k, &plane.original_scaling, extensions, index)?;
            let coefficient = in_original(k, entry, center)?
                .multiply(&below, k)?
                .multiply(&scale, k)?;
            entries.push((index, coefficient));
        }
        result.push(entries);
    }
    Ok(result)
}

//! One root, `yⁿ = f(x)`: the curve's integral basis is known.

use verin_arithmetic::Rational;

use super::{BasisInMonomials, Model, Preparation, coordinate};
use crate::derivation::OrdinaryDerivation;
use crate::error::{Error, Result};
use crate::field::{Field, RationalField};
use crate::fraction::Fraction;
use crate::function_field::{Element, FunctionField};
use crate::outcome::IncompleteReason;
use crate::polynomial::{self, Polynomial};
use crate::superelliptic::{Superelliptic, greatest_common_divisor};

/// The equation and the coefficients of the `zʲ`, in one coordinate.
struct Differential {
    curve: Superelliptic<Rational>,
    coefficients: Vec<Fraction<Rational>>,
}

/// `Σ integrand[j] yʲ dx`, not zero, where `integrand[0]` is: that is the
/// trace.
pub(super) fn prepare<'r>(
    k: RationalField<'r>,
    degree: usize,
    f: &Fraction<Rational>,
    integrand: &[Fraction<Rational>],
) -> Result<Preparation<'r>> {
    // Only powers of w = y^step occur, and w^(degree/step) = f.
    let step = integrand
        .iter()
        .enumerate()
        .filter(|(_, c)| !c.is_zero())
        .fold(degree, |common, (j, _)| greatest_common_divisor(common, j));
    let n = degree / step;
    // With f = P/Q: (Q w)ⁿ = P Q^(n−1) = c Π gᵢ^i, and z = Q w / s with
    // s = Π gᵢ^⌊i/n⌋ leaves the exponents i mod n.
    let (top, bottom) = (f.numerator(), f.denominator());
    let radicand = polynomial::multiply(&k, top, &polynomial::power(&k, bottom, n - 1)?)?;
    let mut extracted = Polynomial::one(&k);
    let mut by_exponent = vec![Polynomial::one(&k); n];
    for (index, g) in polynomial::square_free(&k, &radicand)?.iter().enumerate() {
        let multiplicity = index + 1;
        let outside = polynomial::power(&k, g, multiplicity / n)?;
        extracted = polynomial::multiply(&k, &extracted, &outside)?;
        let exponent = multiplicity % n;
        if exponent != 0 {
            by_exponent[exponent] = polynomial::multiply(&k, &by_exponent[exponent], g)?;
        }
    }
    let curve = Superelliptic {
        degree: n,
        constant: radicand.leading_coefficient(&k),
        factors: nonconstant(by_exponent),
    };
    let common = curve.common_exponent();
    if common != 1 {
        return Ok(Preparation::Incomplete(
            IncompleteReason::CurveNotIrreducible { components: common },
        ));
    }
    // w = (s/Q) z.
    let from_z = Fraction::new(&k, extracted, bottom.clone())?;
    let mut coefficients = vec![Fraction::zero(&k); n];
    for (j, slot) in coefficients.iter_mut().enumerate().skip(1) {
        if let Some(c) = integrand.get(step * j) {
            *slot = c.multiply(&from_z.power(j, &k)?, &k)?;
        }
    }
    let to_z = from_z.inverse(&k)?;
    let original = Differential {
        curve,
        coefficients,
    };
    if original.curve.radicand_degree() % n == 0 {
        let (field, derivatives) = original.curve.function_field(&k, &OrdinaryDerivation)?;
        let element = original.element(&k, &field)?;
        // dx has a double pole at each unramified place at infinity.
        if field
            .degree_at_infinity(&element)
            .is_none_or(|order| order <= -2)
        {
            let basis = basis_in_powers(&k, &original.curve, &to_z, None)?;
            return Ok(Preparation::Ready(Box::new(Model {
                field,
                derivatives,
                integrand: element,
                center: None,
                basis: in_monomials(basis, step, degree),
            })));
        }
    }
    let center = original.regular_point(&k)?;
    let moved = original.moved(&k, &center)?;
    let (field, derivatives) = moved.curve.function_field(&k, &OrdinaryDerivation)?;
    let element = moved.element(&k, &field)?;
    if field
        .degree_at_infinity(&element)
        .is_some_and(|order| order > -2)
    {
        return Err(Error::Internal("a regular point became a pole"));
    }
    let basis = basis_in_powers(&k, &moved.curve, &to_z, Some((&center, original.twist())))?;
    Ok(Preparation::Ready(Box::new(Model {
        field,
        derivatives,
        integrand: element,
        center: Some(center),
        basis: in_monomials(basis, step, degree),
    })))
}

/// `bⱼ = basis[j] · y^(step · j)`.
fn in_monomials(basis: Vec<Fraction<Rational>>, step: usize, degree: usize) -> BasisInMonomials {
    BasisInMonomials {
        entries: basis
            .into_iter()
            .enumerate()
            .map(|(j, coefficient)| vec![(step * j, coefficient)])
            .collect(),
        dimension: degree,
    }
}

fn nonconstant(by_exponent: Vec<Polynomial<Rational>>) -> Vec<(usize, Polynomial<Rational>)> {
    by_exponent
        .into_iter()
        .enumerate()
        .filter(|(_, g)| !g.is_constant())
        .collect()
}

impl Differential {
    /// `e` with `z t^e` integral and infinity unramified: `⌈deg f / n⌉`.
    fn twist(&self) -> usize {
        self.curve.radicand_degree().div_ceil(self.curve.degree)
    }

    /// The differential's coordinates in the integral basis:
    /// `zʲ = bⱼ Π g_r^⌊r j/n⌋`.
    fn element<'r>(
        &self,
        k: &RationalField<'r>,
        field: &FunctionField<RationalField<'r>>,
    ) -> Result<Element<Rational>> {
        let mut sum = field.element(field.zero_coordinates(), Polynomial::one(k))?;
        for (j, c) in self.coefficients.iter().enumerate() {
            if c.is_zero() {
                continue;
            }
            let mut coordinates = field.zero_coordinates();
            coordinates[j] = polynomial::multiply(k, c.numerator(), &cleared(k, &self.curve, j)?)?;
            let term = field.element(coordinates, c.denominator().clone())?;
            sum = field.add(&sum, &term)?;
        }
        Ok(sum)
    }

    /// The first of 0, 1, −1, 2, … that is neither a branch point nor a pole
    /// of a coefficient. There are finitely many of those.
    fn regular_point(&self, k: &RationalField<'_>) -> Result<Rational> {
        let mut candidate = 0;
        loop {
            k.run().check()?;
            let point = k.integer(candidate)?;
            let mut regular = true;
            for (_, g) in &self.curve.factors {
                regular &= !polynomial::evaluate(k, g, &point)?.is_zero();
            }
            for c in &self.coefficients {
                regular &= coordinate::is_regular_at(k, c, &point)?;
            }
            if regular {
                return Ok(point);
            }
            candidate = coordinate::next_candidate(candidate);
        }
    }

    /// The same differential for `t = 1/(x − a)` and the new root `z t^e`:
    /// `g(a + 1/t) = t^(−deg g) ĝ(t)` with `deg ĝ = deg g`, as `g(a) ≠ 0`,
    /// so the new radicand is `c Π ĝ_r^r · t^(n e − deg f)`, of degree `n e`.
    fn moved(&self, k: &RationalField<'_>, a: &Rational) -> Result<Differential> {
        let n = self.curve.degree;
        let mut constant = self.curve.constant.clone();
        let mut by_exponent = vec![Polynomial::one(k); n];
        for (r, g) in &self.curve.factors {
            let turned = coordinate::reversed_at(k, g, a)?;
            let lead = Polynomial::constant(k, turned.leading_coefficient(k));
            let power = polynomial::power(k, &lead, *r)?.leading_coefficient(k);
            constant = k.multiply(&constant, &power)?;
            by_exponent[*r] = polynomial::monic(k, &turned)?;
        }
        let twist = self.twist();
        // Below n, and ĝ(0) is the leading coefficient 1 of g: no factor t
        // yet.
        let exponent = n * twist - self.curve.radicand_degree();
        let t = Polynomial::monomial(k, Rational::ONE, 1);
        if exponent != 0 {
            by_exponent[exponent] = polynomial::multiply(k, &by_exponent[exponent], &t)?;
        }
        let mut coefficients = Vec::with_capacity(n);
        for (j, c) in self.coefficients.iter().enumerate() {
            if c.is_zero() {
                coefficients.push(Fraction::zero(k));
                continue;
            }
            // c(a + 1/t) z^j dx = −c(a + 1/t) t^(−e j − 2) (z t^e)^j dt.
            let turned = coordinate::in_new(k, c, a)?.negate(k)?;
            let lowered = polynomial::power(k, &t, twist * j + 2)?;
            let lowered = Fraction::from_polynomial(k, lowered).inverse(k)?;
            coefficients.push(turned.multiply(&lowered, k)?);
        }
        Ok(Differential {
            curve: Superelliptic {
                degree: n,
                constant,
                factors: nonconstant(by_exponent),
            },
            coefficients,
        })
    }
}

/// `Π g_r^⌊r j/n⌋ = zʲ/bⱼ`.
fn cleared<K: Field>(
    k: &K,
    curve: &Superelliptic<K::Element>,
    j: usize,
) -> Result<Polynomial<K::Element>> {
    let mut product = Polynomial::one(k);
    for (r, g) in &curve.factors {
        let power = polynomial::power(k, g, r * j / curve.degree)?;
        product = polynomial::multiply(k, &product, &power)?;
    }
    Ok(product)
}

/// The factors of the basis in the powers of the root:
/// `bⱼ = (z t^e)ʲ / Π ĝ_r^⌊r j/n⌋` with `z = to_z · w`.
fn basis_in_powers(
    k: &RationalField<'_>,
    curve: &Superelliptic<Rational>,
    to_z: &Fraction<Rational>,
    center: Option<(&Rational, usize)>,
) -> Result<Vec<Fraction<Rational>>> {
    let point = center.map(|(a, _)| a);
    let twist = Polynomial::monomial(k, Rational::ONE, center.map_or(0, |(_, e)| e));
    let root = to_z.multiply(&coordinate::in_original(k, &twist, point)?, k)?;
    let mut basis = Vec::with_capacity(curve.degree);
    for j in 0..curve.degree {
        let below = coordinate::in_original(k, &cleared(k, curve, j)?, point)?.inverse(k)?;
        basis.push(root.power(j, k)?.multiply(&below, k)?);
    }
    Ok(basis)
}

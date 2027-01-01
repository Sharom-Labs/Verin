//! From an integrand `Σ cⱼ(x) yʲ dx`, `yⁿ = f(x)`, to a differential on a
//! curve in normal form, in a coordinate for which `x = ∞` is unramified and
//! has no pole of it. Then every pole is at a finite place, and ideals are
//! all the divisors that occur.

use verin_arithmetic::Rational;

use crate::derivation::{BasisDerivatives, OrdinaryDerivation};
use crate::error::{Error, Result};
use crate::field::{Field, NumberField, RationalField};
use crate::fraction::Fraction;
use crate::function_field::{Element, FunctionField};
use crate::outcome::IncompleteReason;
use crate::polynomial::{self, Polynomial};
use crate::superelliptic::{Superelliptic, greatest_common_divisor};

/// The differential `Σ coefficients[j] yʲ dx` with `y^degree = radicand`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AlgebraicIntegrand {
    pub degree: usize,
    pub radicand: Fraction<Rational>,
    /// At most `degree` many.
    pub coefficients: Vec<Fraction<Rational>>,
}

/// The differential on its curve. With a `center` `a` the curve's
/// coordinate is `t = 1/(x − a)`; without one it is `x`.
pub struct Model<'r> {
    pub field: FunctionField<RationalField<'r>>,
    pub derivatives: BasisDerivatives<Rational>,
    /// The differential divided by `dt` or `dx`.
    pub integrand: Element<Rational>,
    pub center: Option<Rational>,
    /// `bⱼ = basis[j] · y^(step · j)`, in the original coordinate.
    basis: Vec<Fraction<Rational>>,
    step: usize,
    degree: usize,
}

pub enum Preparation<'r> {
    /// No root occurs.
    Rational,
    Ready(Box<Model<'r>>),
    Incomplete(IncompleteReason),
}

/// The equation and the coefficients of the `zʲ`, in one coordinate.
struct Differential {
    curve: Superelliptic<Rational>,
    coefficients: Vec<Fraction<Rational>>,
}

impl<'r> Model<'r> {
    /// The model of all terms of `integrand` but the one without `y`.
    pub fn new(k: RationalField<'r>, integrand: &AlgebraicIntegrand) -> Result<Preparation<'r>> {
        let degree = integrand.degree;
        if degree == 0 || integrand.coefficients.len() > degree || integrand.radicand.is_zero() {
            return Err(Error::InvalidInput("an algebraic integrand is malformed"));
        }
        // Only powers of w = y^step occur, and w^(degree/step) = f.
        let step = integrand
            .coefficients
            .iter()
            .enumerate()
            .filter(|(_, c)| !c.is_zero())
            .fold(degree, |common, (j, _)| greatest_common_divisor(common, j));
        let n = degree / step;
        if n == 1 {
            return Ok(Preparation::Rational);
        }
        // With f = P/Q: (Q w)ⁿ = P Q^(n−1) = c Π gᵢ^i, and z = Q w / s with
        // s = Π gᵢ^⌊i/n⌋ leaves the exponents i mod n.
        let (top, bottom) = (
            integrand.radicand.numerator(),
            integrand.radicand.denominator(),
        );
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
            return Ok(Preparation::Incomplete(IncompleteReason::RadicandIsPower {
                exponent: common,
            }));
        }
        // w = (s/Q) z.
        let from_z = Fraction::new(&k, extracted, bottom.clone())?;
        let mut coefficients = vec![Fraction::zero(&k); n];
        for (j, slot) in coefficients.iter_mut().enumerate().skip(1) {
            if let Some(c) = integrand.coefficients.get(step * j) {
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
                    basis,
                    step,
                    degree,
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
            basis,
            step,
            degree,
        })))
    }

    /// The coefficients of `1, y, …, y^(degree − 1)` of an element of the
    /// curve's field, over an extension of the constants, in `x`.
    pub fn in_powers_of_root(
        &self,
        constants: &NumberField<'r>,
        element: &Element<Polynomial<Rational>>,
    ) -> Result<Vec<Fraction<Polynomial<Rational>>>> {
        let center = self.center.as_ref().map(|a| constants.embed(a));
        let below =
            in_original(constants, element.denominator(), center.as_ref())?.inverse(constants)?;
        let mut result = vec![Fraction::zero(constants); self.degree];
        for (j, (entry, basis)) in element.numerators().iter().zip(&self.basis).enumerate() {
            let basis = Fraction::new(
                constants,
                constants.embed_polynomial(basis.numerator()),
                constants.embed_polynomial(basis.denominator()),
            )?;
            result[self.step * j] = in_original(constants, entry, center.as_ref())?
                .multiply(&below, constants)?
                .multiply(&basis, constants)?;
        }
        Ok(result)
    }

    /// The same over ℚ.
    pub fn rational_in_powers_of_root(
        &self,
        element: &Element<Rational>,
    ) -> Result<Vec<Fraction<Rational>>> {
        let k = self.field.constants();
        let below = in_original(k, element.denominator(), self.center.as_ref())?.inverse(k)?;
        let mut result = vec![Fraction::zero(k); self.degree];
        for (j, (entry, basis)) in element.numerators().iter().zip(&self.basis).enumerate() {
            result[self.step * j] = in_original(k, entry, self.center.as_ref())?
                .multiply(&below, k)?
                .multiply(basis, k)?;
        }
        Ok(result)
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
        let mut candidate: i64 = 0;
        loop {
            k.run().check()?;
            let point = k.integer(candidate)?;
            let mut regular = true;
            for (_, g) in &self.curve.factors {
                regular &= !polynomial::evaluate(k, g, &point)?.is_zero();
            }
            for c in &self.coefficients {
                regular &= !polynomial::evaluate(k, c.denominator(), &point)?.is_zero();
            }
            if regular {
                return Ok(point);
            }
            candidate = if candidate > 0 {
                -candidate
            } else {
                1 - candidate
            };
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
            let turned = reversed_at(k, g, a)?;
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
            let above = reversed_at(k, c.numerator(), a)?;
            let below = reversed_at(k, c.denominator(), a)?;
            let above = polynomial::negate(k, &above)?;
            let raised = polynomial::power(k, &t, c.denominator().degree_or_zero())?;
            let lowered = polynomial::power(k, &t, c.numerator().degree_or_zero() + twist * j + 2)?;
            coefficients.push(Fraction::new(
                k,
                polynomial::multiply(k, &above, &raised)?,
                polynomial::multiply(k, &below, &lowered)?,
            )?);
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

/// `t^(deg p) p(a + 1/t)`.
fn reversed_at<K: Field>(
    k: &K,
    p: &Polynomial<K::Element>,
    a: &K::Element,
) -> Result<Polynomial<K::Element>> {
    let shifted = polynomial::compose(k, p, &Polynomial::new(k, vec![a.clone(), k.one()]))?;
    let mut coefficients = shifted.coefficients().to_vec();
    coefficients.reverse();
    Ok(Polynomial::new(k, coefficients))
}

/// A polynomial in the curve's coordinate as a function of `x`:
/// `p(1/(x − a)) = p̂(x − a)/(x − a)^(deg p)` with the coefficients reversed.
fn in_original<K: Field>(
    k: &K,
    p: &Polynomial<K::Element>,
    center: Option<&K::Element>,
) -> Result<Fraction<K::Element>> {
    let Some(a) = center else {
        return Ok(Fraction::from_polynomial(k, p.clone()));
    };
    let line = Polynomial::new(k, vec![k.negate(a)?, k.one()]);
    let mut coefficients = p.coefficients().to_vec();
    coefficients.reverse();
    let above = polynomial::compose(k, &Polynomial::new(k, coefficients), &line)?;
    let below = polynomial::power(k, &line, p.degree_or_zero())?;
    Fraction::new(k, above, below)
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
    let root = to_z.multiply(&in_original(k, &twist, point)?, k)?;
    let mut basis = Vec::with_capacity(curve.degree);
    for j in 0..curve.degree {
        let below = in_original(k, &cleared(k, curve, j)?, point)?.inverse(k)?;
        basis.push(root.power(j, k)?.multiply(&below, k)?);
    }
    Ok(basis)
}

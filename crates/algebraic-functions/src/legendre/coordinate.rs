//! The coordinate in which the radicand is even.
//!
//! Let `p` be a point with `P(p) ≠ 0`. In `z = 1/(x − p)`,
//! `P = (A z⁴ + B z³ + C z² + D z + E)/z⁴` with the Taylor coefficients of
//! `P` at `p`, and `w = z − c` with `c = −B/(4A)` removes the cubic term. The
//! linear term is then `(B³ − 4ABC + 8A²D)/(8A²)`. Its numerator, as a
//! polynomial in `p`, is the covariant of degree 6 of the quartic: its roots
//! are the fixed points of the three involutions that permute the branch
//! points in pairs. None of them is a branch point: `A = 0` would give
//! `B = 0`, a double root.
//!
//! At such a `p`, with `v = 1/w = (x − p)/ℓ` and `ℓ = 1 − c (x − p)`,
//!
//! `P = ℓ⁴ G(v²)`,  `dv = dx/ℓ²`,  so  `dx/√P = dv/√G(v²)`
//!
//! with the positive roots. Exchanging 0 and ∞, `1/v` has the same form with
//! the coefficients of `G` in the opposite order and `dx/√P = −dv/√G(v²)`.

use verin_arithmetic::Rational;

use super::real_numbers::{Number, RealNumbers, RealRoot};
use crate::error::{Error, Result};
use crate::field::{BaseField, Field, NumberField, RationalField};
use crate::fraction::Fraction;
use crate::polynomial::{self, Polynomial};

/// `v = numerator/denominator`, both linear or constant, with
/// `dv/dx = orientation/denominator²`.
#[derive(Clone, Debug, PartialEq)]
pub struct Coordinate<E> {
    pub numerator: Polynomial<E>,
    pub denominator: Polynomial<E>,
    /// 1 or −1.
    pub orientation: i64,
}

/// A coordinate whose point 0 is in an interval with `P > 0`.
pub(super) struct Chart {
    pub(super) coordinate: Coordinate<Number>,
    /// `G`, with `G(0) > 0` and two different real roots, none of them 0.
    pub(super) quadratic: Polynomial<Number>,
    /// The roots of `G`, ascending.
    pub(super) roots: [Number; 2],
}

/// Charts for all real points with `P > 0`; `None` when there are none.
///
/// Four real branch points: two of the three involutions have real fixed
/// points, and for one of these both are in intervals with `P > 0`, one in
/// each. Two real branch points: the fixed points of the only real one are
/// on both sides. None: the one that exchanges conjugate branch points has
/// `G > 0` everywhere, and one chart reaches all points.
pub(super) fn charts<'r>(
    k: &RationalField<'r>,
    radicand: &Polynomial<Rational>,
) -> Result<Option<(RealNumbers<'r>, Vec<Chart>)>> {
    let mut factors = k.factor(&covariant(k, radicand)?)?;
    factors.sort_by_key(Polynomial::degree_or_zero);
    for factor in &factors {
        let base = NumberField::new(k.clone(), factor)?;
        let point = base.generator()?;
        let (shift, quadratic) = at_fixed_point(&base, radicand, &point)?;
        let [a, b, d] = &quadratic;
        let discriminant = base.subtract(
            &base.multiply(b, b)?,
            &base.multiply(&base.integer(4)?, &base.multiply(a, d)?)?,
        )?;
        for root in RealRoot::all(k, factor)? {
            k.run().check()?;
            // Two different real roots, and a positive value at 0 or ∞.
            if root.sign(k, &discriminant)? <= 0 || (root.sign(k, a)? < 0 && root.sign(k, d)? < 0) {
                continue;
            }
            let numbers = RealNumbers::new(&base, root, &discriminant)?;
            let charts = charts_at(&numbers, &point, &shift, &quadratic)?;
            return Ok(Some((numbers, charts)));
        }
    }
    Ok(None)
}

/// `B³ − 4ABC + 8A²D` with `A = P`, `B = P′`, `C = P″/2`, and `D = P‴/6`.
fn covariant(k: &RationalField<'_>, p: &Polynomial<Rational>) -> Result<Polynomial<Rational>> {
    let first = polynomial::derivative(k, p)?;
    let second = polynomial::derivative(k, &first)?;
    let third = polynomial::derivative(k, &second)?;
    // 8 D = 4/3 P‴ and 4 C = 2 P″.
    let third = polynomial::scale(k, &third, &k.divide(&k.integer(4)?, &k.integer(3)?)?)?;
    let second = polynomial::scale(k, &second, &k.integer(2)?)?;
    let cube = polynomial::power(k, &first, 3)?;
    let product = polynomial::multiply(k, &polynomial::multiply(k, p, &first)?, &second)?;
    let square = polynomial::multiply(k, &polynomial::multiply(k, p, p)?, &third)?;
    polynomial::add(k, &polynomial::subtract(k, &cube, &product)?, &square)
}

/// `c` and the coefficients of `G`, from the constant one up.
type AtPoint = (Polynomial<Rational>, [Polynomial<Rational>; 3]);

fn at_fixed_point(
    field: &NumberField<'_>,
    radicand: &Polynomial<Rational>,
    point: &Polynomial<Rational>,
) -> Result<AtPoint> {
    let linear = Polynomial::new(field, vec![point.clone(), field.one()]);
    let taylor = polynomial::compose(field, &field.embed_polynomial(radicand), &linear)?;
    let a = taylor.coefficient(field, 0);
    let b = taylor.coefficient(field, 1);
    let shift = field.negate(&field.divide(&b, &field.multiply(&field.integer(4)?, &a)?)?)?;
    // A z⁴ + … + E at z = w + c.
    let reversed = Polynomial::new(
        field,
        (0..=4)
            .rev()
            .map(|i| taylor.coefficient(field, i))
            .collect(),
    );
    let linear = Polynomial::new(field, vec![shift.clone(), field.one()]);
    let even = polynomial::compose(field, &reversed, &linear)?;
    if !field.is_zero(&even.coefficient(field, 1)) || !field.is_zero(&even.coefficient(field, 3)) {
        return Err(Error::Internal("a fixed point gives no even radicand"));
    }
    let coefficients = [4, 2, 0].map(|i| even.coefficient(field, i));
    Ok((shift, coefficients))
}

fn charts_at(
    numbers: &RealNumbers<'_>,
    point: &Polynomial<Rational>,
    shift: &Polynomial<Rational>,
    quadratic: &[Polynomial<Rational>; 3],
) -> Result<Vec<Chart>> {
    let field = numbers.field();
    let base = field.base();
    let embed = |values: Vec<Polynomial<Rational>>| {
        Polynomial::new(field, values.iter().map(|c| field.embed(c)).collect())
    };
    let above = embed(vec![base.negate(point)?, base.one()]);
    let below = embed(vec![
        base.add(&base.one(), &base.multiply(shift, point)?)?,
        base.negate(shift)?,
    ]);
    let [a, b, d] = quadratic;
    let mut charts = Vec::new();
    if numbers.sign(&field.embed(a))? > 0 {
        charts.push(Chart {
            coordinate: Coordinate {
                numerator: above.clone(),
                denominator: below.clone(),
                orientation: 1,
            },
            quadratic: embed(vec![a.clone(), b.clone(), d.clone()]),
            roots: roots(numbers, b, d)?,
        });
        // With G > 0 for all v² ≥ 0, this one reaches every point.
        if numbers.sign(&charts[0].roots[1])? < 0 {
            return Ok(charts);
        }
    }
    if numbers.sign(&field.embed(d))? > 0 {
        charts.push(Chart {
            coordinate: Coordinate {
                numerator: below,
                denominator: above,
                orientation: -1,
            },
            quadratic: embed(vec![d.clone(), b.clone(), a.clone()]),
            roots: roots(numbers, b, a)?,
        });
    }
    Ok(charts)
}

/// The roots `(−b ± √D)/(2 d)` of `d V² + b V + …`, ascending.
fn roots(
    numbers: &RealNumbers<'_>,
    b: &Polynomial<Rational>,
    d: &Polynomial<Rational>,
) -> Result<[Number; 2]> {
    let field = numbers.field();
    let root = numbers.square_root()?;
    let center = field.negate(&field.embed(b))?;
    let scale = field.inverse(&field.multiply(&field.integer(2)?, &field.embed(d))?)?;
    let first = field.multiply(&field.subtract(&center, &root)?, &scale)?;
    let second = field.multiply(&field.add(&center, &root)?, &scale)?;
    Ok(if numbers.sign(&field.subtract(&second, &first)?)? > 0 {
        [first, second]
    } else {
        [second, first]
    })
}

impl<E: Clone + PartialEq + std::fmt::Debug> Coordinate<E> {
    /// `f(v(x))` for a rational function `f`.
    pub(super) fn substitute<K: Field<Element = E>>(
        &self,
        k: &K,
        f: &Fraction<E>,
    ) -> Result<Fraction<E>> {
        substitute(k, f, &self.numerator, &self.denominator)
    }

    /// `f(x(v))`, with `x = (n₀ − d₀ v)/(d₁ v − n₁)`.
    pub(super) fn substitute_inverse<K: Field<Element = E>>(
        &self,
        k: &K,
        f: &Fraction<E>,
    ) -> Result<Fraction<E>> {
        let (n, d) = (&self.numerator, &self.denominator);
        let above = Polynomial::new(
            k,
            vec![n.coefficient(k, 0), k.negate(&d.coefficient(k, 0))?],
        );
        let below = Polynomial::new(
            k,
            vec![k.negate(&n.coefficient(k, 1))?, d.coefficient(k, 1)],
        );
        substitute(k, f, &above, &below)
    }

    /// `v`; `None` for infinity.
    pub(super) fn at<K: Field<Element = E>>(&self, k: &K, x: &E) -> Result<Option<E>> {
        let below = polynomial::evaluate(k, &self.denominator, x)?;
        if k.is_zero(&below) {
            return Ok(None);
        }
        let above = polynomial::evaluate(k, &self.numerator, x)?;
        k.divide(&above, &below).map(Some)
    }
}

/// `f(above/below)`.
fn substitute<K: Field>(
    k: &K,
    f: &Fraction<K::Element>,
    above: &Polynomial<K::Element>,
    below: &Polynomial<K::Element>,
) -> Result<Fraction<K::Element>> {
    let size = f
        .numerator()
        .degree_or_zero()
        .max(f.denominator().degree_or_zero());
    let homogeneous = |p: &Polynomial<K::Element>| -> Result<Polynomial<K::Element>> {
        let mut sum = Polynomial::zero();
        for (i, c) in p.coefficients().iter().enumerate() {
            let term = polynomial::multiply(
                k,
                &polynomial::power(k, above, i)?,
                &polynomial::power(k, below, size - i)?,
            )?;
            sum = polynomial::add(k, &sum, &polynomial::scale(k, &term, c)?)?;
        }
        Ok(sum)
    };
    Fraction::new(
        k,
        homogeneous(f.numerator())?,
        homogeneous(f.denominator())?,
    )
}

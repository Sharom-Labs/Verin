//! Hyperelliptic integrals that are sums of two elliptic ones.
//!
//! Let `P(x) = Q((x − c)²)`. With `t = (x − c)²` and `R = e(t) + (x − c) o(t)`,
//!
//! `∫ R dx/√P = sign(x − c) ∫ (e/2) dt/√(t Q(t)) + ∫ (o/2) dt/√Q(t)`,
//!
//! as `dx = dt/(2 (x − c))` and `x − c = sign(x − c) √t`. For `Q` of degree 3
//! both are elliptic, and for degree 4 the second one is. This is the
//! classical reduction (Jacobi 1832) for curves of genus 2 with an
//! involution besides `y ↦ −y`; in general the Jacobian variety is simple,
//! and nothing of this kind exists.

use verin_arithmetic::{Integer, Rational};
use verin_polynomials::RationalPolynomial;

use super::normal::{even_and_odd, every_other};
use super::real_numbers::Number;
use super::{LegendreForm, Piece, Refusal, legendre_form};
use crate::error::{Error, Result};
use crate::field::{Field, RationalField};
use crate::fraction::Fraction;
use crate::polynomial::{self, Polynomial};

/// The two elliptic integrals in `t = (x − center)²`.
pub struct EvenForms<'r> {
    pub center: Rational,
    /// `Q`.
    pub radicand: Polynomial<Rational>,
    /// `∫ (e/2) dt/√(t Q)`, if `e ≠ 0`.
    pub even: Option<LegendreForm<'r>>,
    /// `∫ (o/2) dt/√Q`, if `o ≠ 0`.
    pub odd: Option<LegendreForm<'r>>,
    /// One for every interval of `t > 0` with `Q > 0`, ascending.
    pub intervals: Vec<Interval>,
}

/// The pieces of the two forms that an interval belongs to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Interval {
    /// A point inside.
    pub sample: Rational,
    pub even: Option<usize>,
    pub odd: Option<usize>,
}

/// `∫ R dx/√P` for a radicand that is symmetric about a point.
pub fn even_forms<'r>(
    k: &RationalField<'r>,
    integrand: &Fraction<Rational>,
    radicand: &Polynomial<Rational>,
) -> Result<std::result::Result<EvenForms<'r>, Refusal>> {
    let degree = radicand.degree_or_zero();
    let derivative = polynomial::derivative(k, radicand)?;
    if !matches!(degree, 6 | 8) || !polynomial::gcd(k, radicand, &derivative)?.is_constant() {
        return Ok(Err(Refusal::Radicand));
    }
    // The mean of the roots.
    let size = k.integer(if degree == 6 { -6 } else { -8 })?;
    let leading = radicand.leading_coefficient(k);
    let center = k.divide(
        &radicand.coefficient(k, degree - 1),
        &k.multiply(&size, &leading)?,
    )?;
    let moved = Polynomial::new(k, vec![center.clone(), k.one()]);
    let centered = polynomial::compose(k, radicand, &moved)?;
    if !every_other(k, &centered, 1).is_zero() {
        return Ok(Err(Refusal::Radicand));
    }
    let in_square = every_other(k, &centered, 0);
    let value = Fraction::new(
        k,
        polynomial::compose(k, integrand.numerator(), &moved)?,
        polynomial::compose(k, integrand.denominator(), &moved)?,
    )?;
    let (even, odd) = even_and_odd(k, &value)?;
    let half = k.inverse(&k.integer(2)?)?;
    let times_square = polynomial::multiply(k, &Polynomial::monomial(k, k.one(), 1), &in_square)?;
    let mut forms = [None, None];
    for (slot, (part, radicand)) in forms
        .iter_mut()
        .zip([(even, &times_square), (odd, &in_square)])
    {
        if part.is_zero() {
            continue;
        }
        match legendre_form(k, &part.scale(&half, k)?, radicand)? {
            Ok(form) => *slot = Some(form),
            Err(refusal) => return Ok(Err(refusal)),
        }
    }
    let [even, odd] = forms;
    let mut intervals = Vec::new();
    for sample in samples(k, &times_square)? {
        if polynomial::evaluate(k, &in_square, &sample)?.signum() <= 0 {
            continue;
        }
        intervals.push(Interval {
            even: piece_at(even.as_ref(), &sample)?,
            odd: piece_at(odd.as_ref(), &sample)?,
            sample,
        });
    }
    if intervals.is_empty() {
        return Ok(Err(Refusal::NowherePositive));
    }
    Ok(Ok(EvenForms {
        center,
        radicand: in_square,
        even,
        odd,
        intervals,
    }))
}

/// A rational number in each interval between the roots of a square-free
/// `t Q(t)` on `t > 0`, ascending.
fn samples(k: &RationalField<'_>, p: &Polynomial<Rational>) -> Result<Vec<Rational>> {
    let run = k.run();
    let (_, primitive) =
        RationalPolynomial::new(p.coefficients().to_vec()).content_and_primitive_part(run)?;
    let roots = primitive.isolate_real_roots(run)?;
    let half = Rational::new(Integer::ONE, Integer::from_i64(2), run)?;
    let mut result = Vec::with_capacity(roots.len());
    for (index, root) in roots.iter().enumerate() {
        // No root is strictly between two isolating intervals, and none at
        // the end of an open one.
        let sample = match roots.get(index + 1) {
            Some(next) => k.multiply(&k.add(&root.upper, &next.lower)?, &half)?,
            None => k.add(&root.upper, &k.one())?,
        };
        if sample.signum() > 0 {
            result.push(sample);
        }
    }
    Ok(result)
}

/// The piece whose interval contains a point where the radicand is
/// positive.
fn piece_at(form: Option<&LegendreForm<'_>>, point: &Rational) -> Result<Option<usize>> {
    let Some(form) = form else {
        return Ok(None);
    };
    for (index, piece) in form.pieces.iter().enumerate() {
        if contains(form, piece, point)? {
            return Ok(Some(index));
        }
    }
    Err(Error::Internal("the pieces of a form leave a point out"))
}

fn contains(form: &LegendreForm<'_>, piece: &Piece<Number>, point: &Rational) -> Result<bool> {
    let field = form.numbers.field();
    let Some(bound) = &piece.bound else {
        return Ok(true);
    };
    let Some(value) = piece.coordinate.at(field, &form.numbers.embed(point))? else {
        return Ok(false);
    };
    let square = field.multiply(&value, &value)?;
    Ok(form.numbers.sign(&field.subtract(bound, &square)?)? > 0)
}

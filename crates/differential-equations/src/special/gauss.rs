//! Equations with three regular singular points, and those with a pair of
//! conjugate ones and infinity: Gauss's equation, after a fractional linear
//! or a quadratic change of the variable.

use verin_kernel::Error;

use super::NamedForm;
use crate::field::{ConstantField, Field, Fraction, FunctionField};
use crate::polynomial::{self, Polynomial};

/// `1 + 4 b` for the coefficient `b` of `1/(x - p)²` in `r`: the square of
/// the difference of the exponents at `p`.
fn difference_squared<K: ConstantField>(
    f: &FunctionField<'_, K>,
    r: &Fraction<K::Element>,
    point: &K::Element,
) -> Result<K::Element, Error> {
    let k = f.constants;
    let linear = f.polynomial(&Polynomial::new(k, vec![k.negate(point)?, k.one()]));
    let scaled = f.multiply(r, &f.multiply(&linear, &linear)?)?;
    let b = k.divide(
        &polynomial::evaluate(k, &scaled.numerator, point)?,
        &polynomial::evaluate(k, &scaled.denominator, point)?,
    )?;
    k.add(&k.one(), &k.multiply(&k.integer(4)?, &b)?)
}

/// The same at infinity, from the coefficient of `1/x²`.
fn difference_at_infinity<K: Field>(k: &K, r: &Fraction<K::Element>) -> Result<K::Element, Error> {
    let gap = r.denominator.degree_or_zero() as i64 - r.numerator.degree_or_zero() as i64;
    let b = if gap == 2 {
        // The denominator is monic.
        r.numerator.leading_coefficient(k)
    } else {
        k.zero()
    };
    k.add(&k.one(), &k.multiply(&k.integer(4)?, &b)?)
}

pub(super) fn regular<K: ConstantField>(
    f: &FunctionField<'_, K>,
    r: &Fraction<K::Element>,
) -> Result<Option<NamedForm<K::Element>>, Error> {
    let k = f.constants;
    let gap = r.denominator.degree_or_zero() as i64 - r.numerator.degree_or_zero() as i64;
    if f.is_zero(r) || gap < 2 {
        return Ok(None);
    }
    let factors = k.factor(&r.denominator)?;
    if factors.iter().any(|(_, order)| *order > 2) {
        return Ok(None);
    }
    let mut points = Vec::new();
    for (factor, _) in &factors {
        if factor.degree() == Some(1) {
            points.push(k.negate(&factor.coefficient(k, 0))?);
        }
    }
    if points.len() == factors.len() {
        return match points.as_slice() {
            [first, second] => {
                // ξ = (x - p₁)/(p₂ - p₁)
                let width = k.inverse(&k.subtract(second, first)?)?;
                let line = Polynomial::new(k, vec![k.negate(first)?, k.one()]);
                Ok(Some(NamedForm::Gauss {
                    argument: f.polynomial(&polynomial::scale(k, &line, &width)?),
                    at_zero: difference_squared(f, r, first)?,
                    at_one: difference_squared(f, r, second)?,
                    at_infinity: difference_at_infinity(k, r)?,
                }))
            }
            [first, second, third] if gap >= 4 => {
                // ξ = (x - p₁)(p₂ - p₃)/((x - p₃)(p₂ - p₁)), at infinity
                // an ordinary point
                let scale = k.divide(&k.subtract(second, third)?, &k.subtract(second, first)?)?;
                let above = Polynomial::new(k, vec![k.negate(first)?, k.one()]);
                let below = Polynomial::new(k, vec![k.negate(third)?, k.one()]);
                Ok(Some(NamedForm::Gauss {
                    argument: f.scale(&f.fraction(&above, &below)?, &scale)?,
                    at_zero: difference_squared(f, r, first)?,
                    at_one: difference_squared(f, r, second)?,
                    at_infinity: difference_squared(f, r, third)?,
                }))
            }
            _ => Ok(None),
        };
    }
    if let [(pair, _)] = factors.as_slice()
        && pair.degree() == Some(2)
    {
        return conjugate_pair(f, r, pair);
    }
    Ok(None)
}

/// The points `m ± √D` and infinity: `ξ = (x - m)²/D` with the exponent
/// difference `1/2` at the branch point `0`, that of the pair at `1`, and
/// half of that at infinity. Both points of the pair must have the same
/// difference; the check of the form decides.
fn conjugate_pair<K: ConstantField>(
    f: &FunctionField<'_, K>,
    r: &Fraction<K::Element>,
    pair: &Polynomial<K::Element>,
) -> Result<Option<NamedForm<K::Element>>, Error> {
    let k = f.constants;
    let quarter = k.ratio(1, 4)?;
    let middle = k.multiply(&pair.coefficient(k, 1), &k.ratio(-1, 2)?)?;
    let square = k.multiply(&middle, &middle)?;
    let gap = k.subtract(&square, &pair.coefficient(k, 0))?;
    let line = f.polynomial(&Polynomial::new(k, vec![k.negate(&middle)?, k.one()]));
    let argument = f.scale(&f.multiply(&line, &line)?, &k.inverse(&gap)?)?;
    // r = (b₀ + b₁ x)/pair²: with equal b at both points, 1/(x - p)² has the
    // coefficient b₀(p)/(p - p̄)² = numerator(p)/(4 D), a constant.
    let scaled = f.multiply(r, &f.polynomial(&polynomial::multiply(k, pair, pair)?))?;
    let (_, value) = polynomial::divide_with_remainder(k, &scaled.numerator, pair)?;
    if value.degree_or_zero() > 0 || scaled.denominator.degree_or_zero() > 0 {
        return Ok(None);
    }
    let b = k.divide(&value.coefficient(k, 0), &k.multiply(&k.integer(4)?, &gap)?)?;
    let at_one = k.add(&k.one(), &k.multiply(&k.integer(4)?, &b)?)?;
    let at_infinity = k.multiply(&difference_at_infinity(k, r)?, &quarter)?;
    Ok(Some(NamedForm::Gauss {
        argument,
        at_zero: quarter,
        at_one,
        at_infinity,
    }))
}

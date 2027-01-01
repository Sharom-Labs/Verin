//! Reduction of `∫ r(V) dv/√G` and `∫ v r(V) dv/√G`, with `V = v²`, by exact
//! derivatives:
//!
//! - `(v h √G)′ √G = h (G + V G′) + 2 V h′ G` for the even part;
//! - `(h √G)′ √G = v (2 h′ G + h G′)` for the odd part.
//!
//! With `h = (V − n)⁻ᵏ` the right side has a pole of order `k + 1` at `n` with
//! the coefficient `−2k n G(n)`, or `−2k G(n)`. When that is zero, the order
//! is `k` with the coefficient `(1 − 2k) (V G)′(n)`, or `(1 − 2k) G′(n)`, which
//! is not zero because `V G` is square-free. So a pole at 0 (even part) or
//! at a root of `G` disappears, and any other becomes simple. With `h = Vᵏ`
//! the degree is lowered to 1 (even part) or 0.

use crate::error::{Error, Result};
use crate::field::Field;
use crate::fraction::Fraction;
use crate::polynomial::{self, Polynomial};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Parity {
    Even,
    Odd,
}

pub(super) struct Reduced<E> {
    /// The `h` of the exact derivative.
    pub(super) exact: Fraction<E>,
    /// Of degree at most 1, or constant for the odd part.
    pub(super) polynomial: Polynomial<E>,
    /// `(n, λ)` for `λ/(V − n)`, where `G(n) ≠ 0`, and `n ≠ 0` for the
    /// even part.
    pub(super) simple: Vec<(E, E)>,
}

/// `poles` has every pole of `r`.
pub(super) fn reduce<K: Field>(
    k: &K,
    quadratic: &Polynomial<K::Element>,
    parity: Parity,
    r: &Fraction<K::Element>,
    poles: &[K::Element],
) -> Result<Reduced<K::Element>> {
    let mut rest = r.clone();
    let mut exact = Fraction::zero(k);
    let mut simple = Vec::new();
    for n in poles {
        let value = polynomial::evaluate(k, quadratic, n)?;
        let removable = k.is_zero(&value) || (parity == Parity::Even && k.is_zero(n));
        loop {
            k.run().check()?;
            let (order, leading) = leading(k, &rest, n)?;
            if order == 0 {
                break;
            }
            if order == 1 && !removable {
                let term = pole(k, n, 1)?.scale(&leading, k)?;
                rest = rest.add(&term.negate(k)?, k)?;
                simple.push((n.clone(), leading));
                break;
            }
            let h = pole(k, n, if removable { order } else { order - 1 })?;
            rest = subtract_derivative(k, quadratic, parity, h, (order, n), (&rest, &mut exact))?;
        }
    }
    if rest.denominator().degree_or_zero() > 0 {
        return Err(Error::Internal("a pole is missing from the list"));
    }
    let kept = match parity {
        Parity::Even => 1,
        Parity::Odd => 0,
    };
    let mut remainder = rest.numerator().clone();
    while remainder.degree_or_zero() > kept {
        k.run().check()?;
        let degree = remainder.degree_or_zero();
        let h = Fraction::from_polynomial(k, Polynomial::monomial(k, k.one(), degree - 1 - kept));
        let image = derivative(k, quadratic, parity, &h)?;
        let factor = k.divide(
            &remainder.leading_coefficient(k),
            &image.numerator().leading_coefficient(k),
        )?;
        exact = exact.add(&h.scale(&factor, k)?, k)?;
        let lowered = polynomial::subtract(
            k,
            &remainder,
            &polynomial::scale(k, image.numerator(), &factor)?,
        )?;
        if !lowered.is_zero() && lowered.degree_or_zero() >= degree {
            return Err(Error::Internal("a degree was not lowered"));
        }
        remainder = lowered;
    }
    Ok(Reduced {
        exact,
        polynomial: remainder,
        simple,
    })
}

/// Cancels the leading coefficient at `at = (order, n)` with a multiple of
/// the derivative for `h`.
fn subtract_derivative<K: Field>(
    k: &K,
    quadratic: &Polynomial<K::Element>,
    parity: Parity,
    h: Fraction<K::Element>,
    at: (usize, &K::Element),
    (rest, exact): (&Fraction<K::Element>, &mut Fraction<K::Element>),
) -> Result<Fraction<K::Element>> {
    let image = derivative(k, quadratic, parity, &h)?;
    let (order, n) = at;
    let (image_order, image_leading) = leading(k, &image, n)?;
    if image_order != order {
        return Err(Error::Internal("a derivative has another order"));
    }
    let (_, rest_leading) = leading(k, rest, n)?;
    let factor = k.divide(&rest_leading, &image_leading)?;
    *exact = exact.add(&h.scale(&factor, k)?, k)?;
    rest.add(&image.scale(&k.negate(&factor)?, k)?, k)
}

/// The right sides of the module's two formulas, without the factor `v`.
fn derivative<K: Field>(
    k: &K,
    quadratic: &Polynomial<K::Element>,
    parity: Parity,
    h: &Fraction<K::Element>,
) -> Result<Fraction<K::Element>> {
    let slope = polynomial::derivative(k, quadratic)?;
    let variable = Polynomial::monomial(k, k.one(), 1);
    let (of_h, of_slope) = match parity {
        Parity::Even => {
            let moved = polynomial::multiply(k, &variable, &slope)?;
            (
                polynomial::add(k, quadratic, &moved)?,
                polynomial::multiply(k, &variable, quadratic)?,
            )
        }
        Parity::Odd => (slope, quadratic.clone()),
    };
    let twice = polynomial::scale(k, &of_slope, &k.integer(2)?)?;
    let first = h.multiply(&Fraction::from_polynomial(k, of_h), k)?;
    let second = h
        .derivative(k)?
        .multiply(&Fraction::from_polynomial(k, twice), k)?;
    first.add(&second, k)
}

/// `(V − n)^−order`.
fn pole<K: Field>(k: &K, n: &K::Element, order: usize) -> Result<Fraction<K::Element>> {
    let linear = Polynomial::new(k, vec![k.negate(n)?, k.one()]);
    Fraction::new(k, Polynomial::one(k), polynomial::power(k, &linear, order)?)
}

/// The order of the pole at `n` and its leading coefficient.
fn leading<K: Field>(
    k: &K,
    f: &Fraction<K::Element>,
    n: &K::Element,
) -> Result<(usize, K::Element)> {
    let linear = Polynomial::new(k, vec![k.negate(n)?, k.one()]);
    let mut below = f.denominator().clone();
    let mut order = 0;
    loop {
        let value = polynomial::evaluate(k, &below, n)?;
        if !k.is_zero(&value) {
            let above = polynomial::evaluate(k, f.numerator(), n)?;
            return Ok((order, k.divide(&above, &value)?));
        }
        below = polynomial::divide_exact(k, &below, &linear)?;
        order += 1;
    }
}

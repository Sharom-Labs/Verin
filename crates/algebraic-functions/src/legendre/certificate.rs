//! The derivative of a Legendre form is the integrand.
//!
//! Only the written form is used, and each step is an identity of rational
//! functions of `x`:
//!
//! - `σ = sin²φ = v² q` satisfies `σ′² P = 4 κ⁻² σ (1 − σ)(1 − mσ)`, which is
//!   `κ φ′/√(1 − m sin²φ) = ± 1/√P`. The sign is that of `v′`, as `sin φ` is
//!   `v` times a positive function and `φ′ ≠ 0`;
//! - so `√P` times the derivatives of `κF`, `κE`, and `κΠ(ν)` are `±1`,
//!   `±(1 − mσ)`, and `±1/(1 − νσ)`;
//! - for `X = a + √ρ b y` with `y = √P` and `N = a² − ρ b² P`,
//!   `y X′/X = y N′/(2N) + √ρ (a (b′P + bP′/2) − a′ b P)/N`. The first terms,
//!   which would be irrational, have to cancel for each `ρ`;
//! - `y (arctan(b y/√ρ))′ = √ρ (b′P + bP′/2)/(ρ + b² P)`.
//!
//! The derivatives of `F`, `E`, and `Π` in `φ` are their definitions; with
//! `HasDerivAt` of an integral in its upper limit (Mathlib) the identities
//! give a formal proof.

use verin_arithmetic::Rational;

use super::normal::{ElementaryTerm, Kind, Piece};
use super::real_numbers::{Number, RealNumbers};
use super::{LegendreForm, NumberTower};
use crate::error::Result;
use crate::field::Field;
use crate::fraction::Fraction;
use crate::polynomial::{self, Polynomial};

impl LegendreForm<'_> {
    /// Whether the derivative of every piece is `integrand/√radicand`.
    pub fn verify(
        &self,
        integrand: &Fraction<Rational>,
        radicand: &Polynomial<Rational>,
    ) -> Result<bool> {
        let k = self.numbers.field();
        let expected = Fraction::new(
            k,
            self.numbers.embed_polynomial(integrand.numerator()),
            self.numbers.embed_polynomial(integrand.denominator()),
        )?;
        let radicand = Fraction::from_polynomial(k, self.numbers.embed_polynomial(radicand));
        for piece in &self.pieces {
            k.run().check()?;
            if !holds(&self.numbers, piece, &expected, &radicand)? {
                return Ok(false);
            }
        }
        Ok(!self.pieces.is_empty())
    }
}

type Function = Fraction<Number>;

fn subtract(k: &NumberTower<'_>, a: &Function, b: &Function) -> Result<Function> {
    a.add(&b.negate(k)?, k)
}

fn holds(
    numbers: &RealNumbers<'_>,
    piece: &Piece<Number>,
    expected: &Function,
    radicand: &Function,
) -> Result<bool> {
    let k = numbers.field();
    let one = Fraction::from_polynomial(k, Polynomial::one(k));
    let orientation = k.integer(piece.coordinate.orientation)?;
    let coordinate = Fraction::new(
        k,
        piece.coordinate.numerator.clone(),
        piece.coordinate.denominator.clone(),
    )?;
    // v′ = ±1/ℓ².
    let slope = Fraction::new(
        k,
        Polynomial::constant(k, orientation.clone()),
        polynomial::power(k, &piece.coordinate.denominator, 2)?,
    )?;
    if piece.coordinate.orientation.abs() != 1
        || coordinate.derivative(k)? != slope
        || numbers.sign(&piece.scale)? <= 0
    {
        return Ok(false);
    }
    let sine = coordinate.power(2, k)?.multiply(&piece.sine, k)?;
    let second = subtract(k, &one, &sine.scale(&piece.parameter, k)?)?;
    let four = k.multiply(&k.integer(4)?, &piece.scale)?;
    let right = subtract(k, &one, &sine)?
        .multiply(&sine, k)?
        .multiply(&second, k)?
        .scale(&four, k)?;
    if sine.derivative(k)?.power(2, k)?.multiply(radicand, k)? != right {
        return Ok(false);
    }

    let mut elliptic = Fraction::from_polynomial(k, Polynomial::constant(k, piece.first.clone()));
    elliptic = elliptic.add(&second.scale(&piece.second, k)?, k)?;
    for (characteristic, coefficient) in &piece.third {
        let below = subtract(k, &one, &sine.scale(characteristic, k)?)?;
        elliptic = elliptic.add(&below.inverse(k)?.scale(coefficient, k)?, k)?;
    }
    let mut sum = elliptic.scale(&orientation, k)?;
    sum = sum.add(&root_derivative(k, &piece.exact, radicand)?, k)?;

    // N′/N for each ρ.
    let mut irrational: Vec<(&Number, Function)> = Vec::new();
    for term in &piece.elementary {
        if numbers.sign(&term.radicand)? <= 0 {
            return Ok(false);
        }
        let (rational, other) = elementary_derivative(k, term, radicand)?;
        sum = sum.add(&rational, k)?;
        match irrational
            .iter_mut()
            .find(|(radicand, _)| **radicand == term.radicand)
        {
            Some((_, known)) => *known = known.add(&other, k)?,
            None => irrational.push((&term.radicand, other)),
        }
    }
    Ok(irrational.iter().all(|(_, rest)| rest.is_zero()) && sum == *expected)
}

/// `b′P + bP′/2 = √P (b √P)′`.
fn root_derivative(k: &NumberTower<'_>, b: &Function, radicand: &Function) -> Result<Function> {
    let half = k.inverse(&k.integer(2)?)?;
    b.derivative(k)?.multiply(radicand, k)?.add(
        &b.multiply(&radicand.derivative(k)?, k)?.scale(&half, k)?,
        k,
    )
}

/// `√P` times the derivative of a term, and its coefficient times `N′/N`.
fn elementary_derivative(
    k: &NumberTower<'_>,
    term: &ElementaryTerm<Number>,
    radicand: &Function,
) -> Result<(Function, Function)> {
    let (a, b) = (&term.rational, &term.root);
    let moved = root_derivative(k, b, radicand)?;
    let square = b.power(2, k)?.multiply(radicand, k)?;
    match term.kind {
        Kind::Arctangent => {
            let constant = Polynomial::constant(k, term.radicand.clone());
            let below = Fraction::from_polynomial(k, constant).add(&square, k)?;
            let value = moved
                .multiply(&below.inverse(k)?, k)?
                .scale(&term.coefficient, k)?;
            Ok((value, Fraction::zero(k)))
        }
        Kind::Logarithm => {
            let norm = subtract(k, &a.power(2, k)?, &square.scale(&term.radicand, k)?)?;
            let inverse = norm.inverse(k)?;
            let crossed = a.derivative(k)?.multiply(b, k)?.multiply(radicand, k)?;
            let above = subtract(k, &a.multiply(&moved, k)?, &crossed)?;
            Ok((
                above.multiply(&inverse, k)?.scale(&term.coefficient, k)?,
                norm.derivative(k)?
                    .multiply(&inverse, k)?
                    .scale(&term.coefficient, k)?,
            ))
        }
    }
}

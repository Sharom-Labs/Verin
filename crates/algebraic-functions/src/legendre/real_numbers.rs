//! Real numbers in a tower `ℚ(θ)(√D)` with a fixed real root `θ` of a
//! polynomial, and `√D > 0`. Signs are decided exactly.

use verin_arithmetic::Rational;
use verin_polynomials::{IntegerPolynomial, RationalPolynomial, RealInterval};

use crate::constants::factor_over;
use crate::error::{Error, Result};
use crate::field::{AlgebraicExtension, Field, NumberField, RationalField};
use crate::polynomial::{self, Polynomial};

/// `ℚ(θ)(√D)`.
pub type NumberTower<'r> = AlgebraicExtension<NumberField<'r>>;

/// An element of the tower: a polynomial in `√D` whose coefficients are
/// polynomials in `θ`.
pub type Number = Polynomial<Polynomial<Rational>>;

#[derive(Clone)]
pub struct RealNumbers<'r> {
    field: NumberTower<'r>,
    root: RealRoot,
    /// `D`, when the second step has degree 2.
    radicand: Option<Polynomial<Rational>>,
}

/// A real root of an irreducible polynomial.
#[derive(Clone)]
pub(super) struct RealRoot {
    polynomial: IntegerPolynomial,
    interval: RealInterval,
    /// Its place among the real roots in ascending order.
    index: usize,
}

impl RealRoot {
    /// The real roots of an irreducible polynomial, ascending.
    pub(super) fn all(k: &RationalField<'_>, p: &Polynomial<Rational>) -> Result<Vec<Self>> {
        let (_, primitive) = RationalPolynomial::new(p.coefficients().to_vec())
            .content_and_primitive_part(k.run())?;
        let intervals = primitive.isolate_real_roots(k.run())?;
        Ok(intervals
            .into_iter()
            .enumerate()
            .map(|(index, interval)| RealRoot {
                polynomial: primitive.clone(),
                interval,
                index,
            })
            .collect())
    }

    /// The sign of `a(θ)`, where `a` has a smaller degree than the minimal
    /// polynomial of `θ`. A nonzero `a` is then not zero at `θ`, so intervals
    /// that shrink to `θ` decide.
    pub(super) fn sign(&self, k: &RationalField<'_>, a: &Polynomial<Rational>) -> Result<i32> {
        if a.is_constant() {
            return Ok(a.coefficient(k, 0).signum());
        }
        let mut interval = self.interval.clone();
        let mut bits = 32;
        loop {
            k.run().check()?;
            if let Some(sign) = sign_on(k, a, &interval)? {
                return Ok(sign);
            }
            interval = self.polynomial.refine_real_root(&interval, bits, k.run())?;
            bits *= 2;
        }
    }
}

/// The sign of `a` on an interval, if Horner's scheme with intervals shows
/// it.
fn sign_on(
    k: &RationalField<'_>,
    a: &Polynomial<Rational>,
    interval: &RealInterval,
) -> Result<Option<i32>> {
    let mut lower = k.zero();
    let mut upper = k.zero();
    for c in a.coefficients().iter().rev() {
        let mut least: Option<Rational> = None;
        let mut greatest: Option<Rational> = None;
        for end in [&lower, &upper] {
            for point in [&interval.lower, &interval.upper] {
                let product = k.multiply(end, point)?;
                if least.as_ref().is_none_or(|known| product < *known) {
                    least = Some(product.clone());
                }
                if greatest.as_ref().is_none_or(|known| product > *known) {
                    greatest = Some(product);
                }
            }
        }
        lower = k.add(&least.unwrap_or_else(|| k.zero()), c)?;
        upper = k.add(&greatest.unwrap_or_else(|| k.zero()), c)?;
    }
    Ok(if lower.signum() > 0 {
        Some(1)
    } else if upper.signum() < 0 {
        Some(-1)
    } else if lower.signum() == 0 && upper.signum() == 0 {
        Some(0)
    } else {
        None
    })
}

impl<'r> RealNumbers<'r> {
    /// `base(√D)` for a positive `D`.
    pub(super) fn new(
        base: &NumberField<'r>,
        root: RealRoot,
        radicand: &Polynomial<Rational>,
    ) -> Result<Self> {
        let quadratic =
            Polynomial::new(base, vec![base.negate(radicand)?, base.zero(), base.one()]);
        for factor in factor_over(base, &quadratic)? {
            if factor.degree_or_zero() == 1
                && root.sign(base.base(), &factor.coefficient(base, 0))? < 0
            {
                // s − r with r > 0.
                return Ok(RealNumbers {
                    field: AlgebraicExtension::new(base.clone(), &factor)?,
                    root,
                    radicand: None,
                });
            }
        }
        Ok(RealNumbers {
            field: AlgebraicExtension::new(base.clone(), &quadratic)?,
            root,
            radicand: Some(radicand.clone()),
        })
    }

    pub fn field(&self) -> &NumberTower<'r> {
        &self.field
    }

    /// The minimal polynomial of `θ`, and the place of `θ` among its real
    /// roots in ascending order.
    pub fn root(&self) -> (&Polynomial<Rational>, usize) {
        (self.field.base().modulus(), self.root.index)
    }

    /// `D`; `None` when the field is `ℚ(θ)`.
    pub fn radicand(&self) -> Option<&Polynomial<Rational>> {
        self.radicand.as_ref()
    }

    pub fn embed(&self, value: &Rational) -> Number {
        self.field.embed(&self.field.base().embed(value))
    }

    /// `√D`.
    pub(super) fn square_root(&self) -> Result<Number> {
        self.field.generator()
    }

    /// −1, 0, or 1.
    pub fn sign(&self, a: &Number) -> Result<i32> {
        let base = self.field.base();
        let k = base.base();
        let first = a.coefficient(base, 0);
        let second = a.coefficient(base, 1);
        let first_sign = self.root.sign(k, &first)?;
        let second_sign = self.root.sign(k, &second)?;
        let Some(radicand) = &self.radicand else {
            return Ok(first_sign);
        };
        if second_sign == 0 || first_sign == second_sign {
            return Ok(first_sign);
        }
        if first_sign == 0 {
            return Ok(second_sign);
        }
        // Opposite signs: the one with the larger square decides.
        let square = base.multiply(&base.multiply(&second, &second)?, radicand)?;
        let difference = base.subtract(&base.multiply(&first, &first)?, &square)?;
        Ok(first_sign * self.root.sign(k, &difference)?)
    }

    pub(super) fn require_positive(&self, a: &Number) -> Result<()> {
        if self.sign(a)? > 0 {
            Ok(())
        } else {
            Err(Error::Internal(
                "a constant of a normal form is not positive",
            ))
        }
    }

    /// A polynomial over ℚ over this field.
    pub(super) fn embed_polynomial(&self, p: &Polynomial<Rational>) -> Polynomial<Number> {
        Polynomial::new(
            &self.field,
            p.coefficients().iter().map(|c| self.embed(c)).collect(),
        )
    }

    /// `p(at)`.
    pub(super) fn value(&self, p: &Polynomial<Number>, at: &Number) -> Result<Number> {
        polynomial::evaluate(&self.field, p, at)
    }
}

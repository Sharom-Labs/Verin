//! Complex conjugation on a normal number field that is not real, and the
//! real field that it fixes.

use verin_arithmetic::Rational;
use verin_polynomials::RationalPolynomial;

use crate::constants::factor_over;
use crate::error::{Error, Result};
use crate::field::{Field, NumberField, RationalField};
use crate::polynomial::{self, Polynomial};

type Number = Polynomial<Rational>;

/// An automorphism `τ` of `L = ℚ(s)` that is complex conjugation for some
/// embedding of `L`, with `L = F(δ)` for the field `F = ℚ(θ)` fixed by `τ`
/// and `δ = s − τ(s)`.
///
/// `θ` stands for any real root of its minimal polynomial. Each of them
/// belongs to an embedding of `L` for which `τ` is complex conjugation, and
/// `δ` is then imaginary: `−δ²` is positive.
pub(super) struct Conjugation<'a, 'r> {
    field: &'a NumberField<'r>,
    /// `τ(s)`.
    image: Number,
    delta: Number,
    half_inverse_delta: Number,
    pub(super) fixed: NumberField<'r>,
    /// Combinations of the powers of `θ`, reduced against each other.
    rows: Vec<Row>,
}

/// An element of `F` with the coefficient 1 at `pivot`, as a polynomial in
/// `s` and as one in `θ`.
struct Row {
    pivot: usize,
    element: Number,
    in_fixed: Number,
}

impl<'a, 'r> Conjugation<'a, 'r> {
    /// `None` when `field` is not normal over ℚ or has a real embedding.
    ///
    /// An automorphism `τ ≠ 1` with `τ² = 1` is complex conjugation for an
    /// embedding `σ` exactly when `σ(F)` is real: conjugation is `σ τ' σ⁻¹`
    /// for some `τ'` of the Galois group, which fixes `F` in that case, so it
    /// is 1 or `τ`, and it is not 1. So the test is whether the minimal
    /// polynomial of `θ` has a real root.
    pub(super) fn new(field: &'a NumberField<'r>) -> Result<Option<Self>> {
        let k = field.base();
        if real_roots(k, field.modulus())? > 0 || field.degree() % 2 == 1 {
            return Ok(None);
        }
        let generator = field.generator()?;
        let factors = factor_over(field, &field.embed_polynomial(field.modulus()))?;
        if factors.len() != field.degree() {
            return Ok(None);
        }
        for factor in &factors {
            let image = field.negate(&factor.coefficient(field, 0))?;
            if image == generator || apply(field, &image, &image)? != generator {
                continue;
            }
            if let Some(found) = Self::with_image(field, image, &generator)? {
                return Ok(Some(found));
            }
        }
        Err(Error::Internal("a normal field has no complex conjugation"))
    }

    fn with_image(
        field: &'a NumberField<'r>,
        image: Number,
        generator: &Number,
    ) -> Result<Option<Self>> {
        let k = field.base();
        let size = field.degree() / 2;
        // s is a root of z² − (s + τ s) z + s τ s, so these two generate F,
        // and all but finitely many of their combinations do.
        let sum = field.add(generator, &image)?;
        let product = field.multiply(generator, &image)?;
        let mut multiple = 0;
        let (modulus, rows) = loop {
            k.run().check()?;
            let step = field.multiply(&product, &field.integer(multiple)?)?;
            let theta = field.add(&sum, &step)?;
            let found = powers(field, &theta)?;
            if found.1.len() == size {
                break found;
            }
            multiple += 1;
        };
        if real_roots(k, &modulus)? == 0 {
            return Ok(None);
        }
        let delta = field.subtract(generator, &image)?;
        let twice = field.add(&delta, &delta)?;
        Ok(Some(Conjugation {
            half_inverse_delta: field.inverse(&twice)?,
            fixed: NumberField::new(*k, &modulus)?,
            field,
            image,
            delta,
            rows,
        }))
    }

    /// `τ(a)`.
    pub(super) fn conjugate(&self, a: &Number) -> Result<Number> {
        apply(self.field, a, &self.image)
    }

    /// `−δ²` in `F`.
    pub(super) fn radicand(&self) -> Result<Number> {
        let square = self.field.multiply(&self.delta, &self.delta)?;
        self.in_fixed(&self.field.negate(&square)?)
    }

    /// `(α, γ)` in `F` with `a = α + γ δ`.
    pub(super) fn parts(&self, a: &Number) -> Result<(Number, Number)> {
        let field = self.field;
        let k = field.base();
        let conjugate = self.conjugate(a)?;
        let half = k.inverse(&k.integer(2)?)?;
        let real = polynomial::scale(k, &field.add(a, &conjugate)?, &half)?;
        let difference = field.subtract(a, &conjugate)?;
        let imaginary = field.multiply(&difference, &self.half_inverse_delta)?;
        Ok((self.in_fixed(&real)?, self.in_fixed(&imaginary)?))
    }

    /// An element fixed by `τ` as a polynomial in `θ`.
    fn in_fixed(&self, a: &Number) -> Result<Number> {
        let k = self.field.base();
        let mut rest = a.clone();
        let mut result = Polynomial::zero();
        for row in &self.rows {
            let factor = rest.coefficient(k, row.pivot);
            if factor.is_zero() {
                continue;
            }
            rest = polynomial::subtract(k, &rest, &polynomial::scale(k, &row.element, &factor)?)?;
            result = polynomial::add(k, &result, &polynomial::scale(k, &row.in_fixed, &factor)?)?;
        }
        if !rest.is_zero() {
            return Err(Error::Internal("a real number is outside the real field"));
        }
        Ok(result)
    }
}

/// `a` with `image` in place of `s`.
fn apply(field: &NumberField<'_>, a: &Number, image: &Number) -> Result<Number> {
    polynomial::evaluate(field, &field.embed_polynomial(a), image)
}

fn real_roots(k: &RationalField<'_>, p: &Number) -> Result<usize> {
    let (_, primitive) =
        RationalPolynomial::new(p.coefficients().to_vec()).content_and_primitive_part(k.run())?;
    primitive
        .real_root_count(None, None, k.run())?
        .ok_or(Error::Internal("a root count without bounds has none"))
}

/// The minimal polynomial of an element over ℚ, and its powers below the
/// degree reduced against each other.
fn powers(field: &NumberField<'_>, theta: &Number) -> Result<(Number, Vec<Row>)> {
    let k = field.base();
    let mut rows: Vec<Row> = Vec::new();
    let mut power = field.one();
    loop {
        let mut element = power.clone();
        let mut in_fixed = Polynomial::monomial(k, k.one(), rows.len());
        for row in &rows {
            let factor = element.coefficient(k, row.pivot);
            if factor.is_zero() {
                continue;
            }
            element =
                polynomial::subtract(k, &element, &polynomial::scale(k, &row.element, &factor)?)?;
            in_fixed =
                polynomial::subtract(k, &in_fixed, &polynomial::scale(k, &row.in_fixed, &factor)?)?;
        }
        let Some(pivot) = element.coefficients().iter().position(|c| !c.is_zero()) else {
            return Ok((in_fixed, rows));
        };
        let scale = k.inverse(&element.coefficient(k, pivot))?;
        rows.push(Row {
            pivot,
            element: polynomial::scale(k, &element, &scale)?,
            in_fixed: polynomial::scale(k, &in_fixed, &scale)?,
        });
        power = field.multiply(&power, theta)?;
    }
}

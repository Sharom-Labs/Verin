//! Roots with a canonical radical form fold to it, so each value has one
//! form: degree 1 (a rational), degree 2 (the quadratic formula), and
//! binomials `a x^n + b` (`|b/a|^(1/n)` times a power of `-1`).

use verin_kernel::{Ctx, Error, Expr, Integer, Rational};
use verin_polynomials::IntegerPolynomial;

/// The radical form of root `index` of the irreducible `polynomial`, if it
/// has one.
pub(crate) fn fold(
    ctx: &Ctx<'_>,
    polynomial: &IntegerPolynomial,
    index: usize,
) -> Result<Option<Expr>, Error> {
    let run = ctx.run();
    let c = polynomial.coefficients();
    let degree = c.len() - 1;
    if degree == 1 {
        let value = Rational::new(c[0].negate(), c[1].clone(), run)?;
        return Ok(Some(number(ctx, &value)?));
    }
    if degree == 2 {
        return quadratic(ctx, &c[2], &c[1], &c[0], index).map(Some);
    }
    let binomial = c[1..degree].iter().all(Integer::is_zero);
    if binomial {
        let q = Rational::new(c[0].negate(), c[degree].clone(), run)?;
        return Binomial::new(ctx, q, degree)?.root(ctx, index).map(Some);
    }
    Ok(None)
}

fn number(ctx: &Ctx<'_>, value: &Rational) -> Result<Expr, Error> {
    if value.is_integer() {
        ctx.integer(value.numerator().clone())
    } else {
        ctx.rational(value.clone())
    }
}

/// `(-b ∓ √D) / (2a)` with `D = b² - 4ac`, `a > 0`: index 0 takes the minus
/// sign (the smaller real root, or the negative imaginary part).
fn quadratic(
    ctx: &Ctx<'_>,
    a: &Integer,
    b: &Integer,
    c: &Integer,
    index: usize,
) -> Result<Expr, Error> {
    let run = ctx.run();
    let discriminant = b
        .multiply(b, run)?
        .subtract(&a.multiply(c, run)?.shift_left(2));
    let twice_a = a.shift_left(1);
    let half = Rational::new(Integer::ONE, Integer::from_i64(2), run)?;
    let root = ctx.power(ctx.integer(discriminant)?, ctx.rational(half)?)?;
    let sign = if index == 0 {
        Integer::from_i64(-1)
    } else {
        Integer::ONE
    };
    let scale = number(ctx, &Rational::new(sign, twice_a.clone(), run)?)?;
    let constant = number(ctx, &Rational::new(b.negate(), twice_a, run)?)?;
    ctx.add(constant, ctx.multiply(scale, root)?)
}

/// `x^n = q` with nonzero rational q. Roots are ρ (-1)^(t/n),
/// where ρ = |q|^(1/n) and t has parity 0 for q > 0 or 1 for q < 0.
pub(crate) struct Binomial {
    radius: Expr,
    degree: usize,
    parity: usize,
}

impl Binomial {
    pub(crate) fn new(ctx: &Ctx<'_>, q: Rational, degree: usize) -> Result<Self, Error> {
        let radius = ctx.power(
            number(ctx, &q.abs())?,
            ctx.rational(Rational::new(
                Integer::ONE,
                Integer::from_u64(degree as u64),
                ctx.run(),
            )?)?,
        )?;
        Ok(Self {
            radius,
            degree,
            parity: usize::from(q.signum() < 0),
        })
    }

    pub(crate) fn negative_real(&self) -> bool {
        self.degree % 2 == self.parity
    }

    pub(crate) fn real_count(&self) -> usize {
        usize::from(self.parity == 0) + usize::from(self.negative_real())
    }

    /// Real roots first, in ascending order. Then consider conjugate
    /// pairs in decreasing angle k/n, which is increasing cos(πk/n),
    /// taking the member with negative imaginary part first.
    pub(crate) fn root(&self, ctx: &Ctx<'_>, index: usize) -> Result<Expr, Error> {
        let n = self.degree as u64;
        let negative = self.negative_real();
        if index == 0 && negative {
            return ctx.multiply(ctx.integer(Integer::from_i64(-1))?, self.radius);
        }
        if self.parity == 0 && index == usize::from(negative) {
            return Ok(self.radius);
        }
        let i = (index - self.real_count()) as u64;
        let largest = n - if negative { 2 } else { 1 };
        let angle = largest - 2 * (i / 2);
        let t = if i.is_multiple_of(2) {
            2 * n - angle
        } else {
            angle
        };
        let exponent = Rational::new(Integer::from_u64(t), Integer::from_u64(n), ctx.run())?;
        let phase = ctx.power(ctx.integer(Integer::from_i64(-1))?, number(ctx, &exponent)?)?;
        ctx.multiply(self.radius, phase)
    }
}

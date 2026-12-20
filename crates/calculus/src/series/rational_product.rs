//! Cauchy products over Q using one shared denominator per factor. Large
//! dense integer products can then use polynomial packing rather than
//! reducing a rational after every multiplication and addition.

use verin_kernel::{Ctx, Error, Integer, Rational};
use verin_polynomials::IntegerPolynomial;

use super::coefficient::Coefficient;

pub(super) fn multiply(
    ctx: &Ctx<'_>,
    a: &[Coefficient],
    b: &[Coefficient],
    n: usize,
) -> Result<Option<Vec<Coefficient>>, Error> {
    const MIN_LENGTH: usize = 48;
    let a = &a[..n.min(a.len())];
    let b = &b[..n.min(b.len())];
    if a.len().min(b.len()) < MIN_LENGTH || !dense_rationals(a) || !dense_rationals(b) {
        return Ok(None);
    }
    let Some((a, da)) = clear(ctx, a)? else {
        return Ok(None);
    };
    let Some((b, db)) = clear(ctx, b)? else {
        return Ok(None);
    };
    let denominator = da.multiply(&db, ctx.run())?;
    let product = a.multiply(&b, ctx.run())?;
    let mut result = Vec::with_capacity(n);
    for x in product.coefficients().iter().take(n) {
        ctx.check()?;
        result.push(Coefficient::Rational(Rational::new(
            x.clone(),
            denominator.clone(),
            ctx.run(),
        )?));
    }
    result.resize(n, Coefficient::zero());
    Ok(Some(result))
}

fn dense_rationals(coefficients: &[Coefficient]) -> bool {
    let mut nonzero = 0;
    for c in coefficients {
        match c {
            Coefficient::Rational(c) => nonzero += usize::from(!c.is_zero()),
            Coefficient::Symbolic(_) => return false,
        }
    }
    nonzero >= coefficients.len() / 3
}

fn clear(
    ctx: &Ctx<'_>,
    coefficients: &[Coefficient],
) -> Result<Option<(IntegerPolynomial, Integer)>, Error> {
    // Do not manufacture large operands out of many unrelated denominators
    // or run a dense product for a sparse series.
    let mut denominator = Integer::ONE;
    for c in coefficients {
        let Coefficient::Rational(c) = c else {
            return Ok(None);
        };
        let d = c.denominator();
        if d != &Integer::ONE && d != &denominator {
            let gcd = denominator.gcd(d, ctx.run())?;
            let (part, _) = d.divide_floor(&gcd, ctx.run())?;
            denominator = denominator.multiply(&part, ctx.run())?;
            if denominator.bit_length() > 8192 {
                return Ok(None);
            }
        }
    }
    let mut values = Vec::with_capacity(coefficients.len());
    for c in coefficients {
        ctx.check()?;
        let Coefficient::Rational(c) = c else {
            unreachable!("rational coefficients")
        };
        values.push(if c.is_zero() {
            Integer::ZERO
        } else {
            let (factor, _) = denominator.divide_floor(c.denominator(), ctx.run())?;
            c.numerator().multiply(&factor, ctx.run())?
        });
    }
    Ok(Some((IntegerPolynomial::new(values), denominator)))
}

//! Cauchy products over Q using one shared denominator per factor. Large
//! dense integer products can then use polynomial packing rather than
//! reducing a rational after every multiplication and addition.

use verin_kernel::{Ctx, Error, Integer, Rational};
use verin_polynomials::IntegerPolynomial;

use super::coefficient::Coefficient;
use super::truncated::{Bound, EXACT, Series};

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
    let product = IntegerPolynomial::new(a).multiply(&IntegerPolynomial::new(b), ctx.run())?;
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
) -> Result<Option<(Vec<Integer>, Integer)>, Error> {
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
    Ok(Some((values, denominator)))
}

/// Divide by a series with a short integer prefix, a unit constant,
/// and no other known nonzero terms. After clearing the numerator's denominators once, all steps
/// of the triangular recurrence are over the integers.
pub(super) fn divide_short(
    ctx: &Ctx<'_>,
    a: &Series,
    b: &Series,
    bound: Bound,
) -> Result<Option<Series>, Error> {
    if a.denominator != b.denominator
        || a.start < 0
        || b.start != 0
        || a.logs != 0
        || a.coefficient_logs != 0
        || b.logs != 0
        || b.coefficient_logs != 0
        || b.coefficients.len() < 2
    {
        return Ok(None);
    }
    // The unknown part of b can first contribute in degree b.order
    // plus the numerator's valuation (also the quotient's valuation).
    let available = if b.is_exact() {
        EXACT
    } else {
        b.order + a.start
    };
    let order = bound.units(a.denominator).min(a.order).min(available);
    if order - a.start < 64 {
        return Ok(None);
    }
    let n = (order - a.start) as usize;
    let prefix = &b.coefficients[..b.coefficients.len().min(8)];
    for chunk in b.coefficients[prefix.len()..].chunks(4096) {
        ctx.check()?;
        if chunk.iter().any(|c| !c.is_zero()) {
            return Ok(None);
        }
    }
    let mut divisor = Vec::with_capacity(prefix.len());
    for coefficient in prefix {
        let Coefficient::Rational(c) = coefficient else {
            return Ok(None);
        };
        if !c.is_integer() {
            return Ok(None);
        }
        divisor.push(c.numerator().clone());
    }
    let Some(unit @ (-1 | 1)) = divisor[0].to_i64() else {
        return Ok(None);
    };
    // Multiply the equation by the constant unit; move all the remaining
    // divisor terms to the right-hand side.
    let terms: Vec<_> = divisor
        .into_iter()
        .enumerate()
        .skip(1)
        .filter(|(_, c)| !c.is_zero())
        .map(|(j, c)| (j, if unit == 1 { c.negate() } else { c }))
        .collect();
    let Some((mut values, denominator)) =
        clear(ctx, &a.coefficients[..a.coefficients.len().min(n)])?
    else {
        return Ok(None);
    };
    values.resize(n, Integer::ZERO);
    for k in 0..n {
        ctx.check()?;
        let rhs = std::mem::replace(&mut values[k], Integer::ZERO);
        let mut sum = if unit == 1 { rhs } else { rhs.negate() };
        for (j, c) in terms.iter().take_while(|(j, _)| *j <= k) {
            let prior = &values[k - j];
            sum = match c.to_i64() {
                Some(1) => sum.add(prior),
                Some(-1) => sum.subtract(prior),
                _ => sum.add_owned(prior.multiply(c, ctx.run())?),
            };
        }
        values[k] = sum;
    }
    let coefficients = values
        .into_iter()
        .map(|value| {
            ctx.check()?;
            Ok(Coefficient::Rational(Rational::new(
                value,
                denominator.clone(),
                ctx.run(),
            )?))
        })
        .collect::<Result<_, Error>>()?;
    Ok(Some(
        Series {
            denominator: a.denominator,
            start: a.start,
            coefficients,
            order,
            logs: 0,
            coefficient_logs: 0,
        }
        .normalized(),
    ))
}

/// Miller's recurrence for a sparse rational unit germ. Normalize by the
/// leading coefficient and use `t = D·z` to run the recurrence over Z.
/// Including the square of the exponent's denominator in D pays for both
/// the explicit denominators of the binomial factors and those from k!:
/// for a prime p dividing that denominator, v_p(k!) ≤ k. For other primes
/// the rational exponent is p-integral and so are its binomial coefficients.
/// Each division is nevertheless checked; failure leaves the original
/// rational recurrence available.
pub(super) fn sparse_power(
    ctx: &Ctx<'_>,
    input: &[Coefficient],
    exponent: &Rational,
    leading: &Rational,
    n: usize,
) -> Result<Option<Vec<Coefficient>>, Error> {
    let Some(r) = exponent.numerator().to_i64() else {
        return Ok(None);
    };
    let Some(s) = exponent.denominator().to_i64() else {
        return Ok(None);
    };
    let Coefficient::Rational(c0) = &input[0] else {
        return Ok(None);
    };
    if let [_, Coefficient::Rational(c1)] = input {
        // There is only one term in each row: the binomial recurrence
        // needs no common-denominator lattice, dot product or sum.
        let unit = c1.divide(c0, ctx.run())?;
        let (r, s) = (i128::from(r), i128::from(s));
        let mut value = leading.clone();
        let mut result = Vec::with_capacity(n);
        result.push(Coefficient::Rational(value.clone()));
        for k in 1..n {
            ctx.check()?;
            let step = Rational::new(
                Integer::from_i128(r - s * (k as i128 - 1)),
                Integer::from_i128(s * k as i128),
                ctx.run(),
            )?;
            value = value.multiply(&step, ctx.run())?;
            if unit.numerator() != unit.denominator() {
                value = value.multiply(&unit, ctx.run())?;
            }
            result.push(Coefficient::Rational(value.clone()));
        }
        return Ok(Some(result));
    }
    let mut terms = Vec::new();
    let mut scale = Integer::ONE;
    for (j, c) in input.iter().take(n).enumerate().skip(1) {
        ctx.check()?;
        if c.is_zero() {
            continue;
        }
        let Coefficient::Rational(c) = c else {
            return Ok(None);
        };
        if terms.len() == 12 || j > 256 {
            return Ok(None);
        }
        let unit = c.divide(c0, ctx.run())?;
        let gcd = scale.gcd(unit.denominator(), ctx.run())?;
        let (factor, _) = unit.denominator().divide_floor(&gcd, ctx.run())?;
        scale = scale.multiply(&factor, ctx.run())?;
        if scale.bit_length() > 16 {
            return Ok(None);
        }
        terms.push((j, unit));
    }
    let scale = scale.multiply(&Integer::from_i128(i128::from(s).pow(2)), ctx.run())?;
    if scale.bit_length() > 32 {
        return Ok(None);
    }
    let s = i128::from(s);
    let mut integer_terms = Vec::with_capacity(terms.len());
    for (j, unit) in terms {
        let d = scale.power(j as u32, ctx.run())?;
        let (factor, _) = d.divide_floor(unit.denominator(), ctx.run())?;
        let value = unit.numerator().multiply(&factor, ctx.run())?;
        let weight = (i128::from(r) + s) * j as i128;
        integer_terms.push((j, value, weight));
    }
    let mut values = Vec::with_capacity(n);
    values.push(Integer::ONE);
    for k in 1..n {
        ctx.check()?;
        let divisor = s * k as i128;
        let mut sum = Integer::ZERO;
        for (j, a, weight) in integer_terms.iter().take_while(|(j, _, _)| *j <= k) {
            let b = &values[k - j];
            if !b.is_zero() && *weight != divisor {
                let term = b.multiply(a, ctx.run())?;
                sum =
                    sum.add_owned(term.multiply(&Integer::from_i128(weight - divisor), ctx.run())?);
            }
        }
        let (value, remainder) = sum.divide_floor(&Integer::from_i128(divisor), ctx.run())?;
        if !remainder.is_zero() {
            return Ok(None);
        }
        values.push(value);
    }
    let mut denominator = leading.denominator().clone();
    let mut result = Vec::with_capacity(n);
    for value in values {
        ctx.check()?;
        result.push(Coefficient::Rational(Rational::new(
            value.multiply(leading.numerator(), ctx.run())?,
            denominator.clone(),
            ctx.run(),
        )?));
        if scale != Integer::ONE {
            denominator = denominator.multiply(&scale, ctx.run())?;
        }
    }
    Ok(Some(result))
}

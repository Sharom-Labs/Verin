//! Logarithmic derivatives that are also exact derivatives. At a normal
//! prime, poles of an exact derivative have order at least two, whereas
//! poles of Dlog have order one. Hence a candidate for Dlog can have no
//! normal factors. At an exponential level v is a coefficient times a
//! power of the monomial. At a primitive level v lies below, but the
//! primitive of Dlog(v) may have a term c*t. Subtract c*Dt and clear the
//! denominator of c before descending. At Q(x) an exact derivative and
//! a logarithmic derivative can agree only at zero. This characterizes
//! the rational span for adjunction tests and for candidate resonances.
use super::*;
use crate::field::RationalField;
use verin_kernel::Rational;

type Rate = (F, F);
type Leading = (Vec<i64>, Rational);

/// Rates and rational factors with those logarithmic derivatives, in
/// the extended field. A primitive contributes its argument, not t.
fn rates(level: &Lower<'_, '_>, upper: &K<'_, '_>) -> Result<Vec<Rate>, Error> {
    let mut all = match &level.previous {
        Some(previous) => rates(previous, &level.qx)?
            .into_iter()
            .map(|(h, t)| Ok((level.promote(upper, &h)?, level.promote(upper, &t)?)))
            .collect::<Result<Vec<_>, Error>>()?,
        None => vec![],
    };
    let factor = if level.exp {
        upper.parameter(level.axis)?
    } else {
        level.promote(upper, &level.argument)?
    };
    all.push((level.promote(upper, &level.h)?, factor));
    Ok(all)
}

/// A leading monomial of a rational function is the quotient of the
/// leading monomials of its numerator and denominator. Lex order on
/// these exponent differences is compatible with multiplication, so
/// subtracting a matching leading term strictly decreases the leader.
pub(super) fn leading(k: &K<'_, '_>, f: &F) -> Result<Option<Leading>, Error> {
    let Some((a, c)) = f.numerator.leading_term() else {
        return Ok(None);
    };
    let (b, d) = f.denominator.leading_term().expect("nonzero denominator");
    let powers = a
        .exponents()
        .iter()
        .zip(b.exponents())
        .map(|(&a, &b)| i64::from(a) - i64::from(b))
        .collect();
    Ok(Some((
        powers,
        Rational::new(c.clone(), d.clone(), k.ctx.run())?,
    )))
}

/// Coordinates in a set of independent rates. Rate independence over
/// Q follows from the no-new-constants tests. At the highest primitive
/// in a relation, the preceding rates already have rational primitives.
/// At the highest exponential, clearing denominators expresses an integer
/// multiple of the rate as the logarithmic derivative of a rational product.
fn coordinates(
    k: &K<'_, '_>,
    target: &F,
    vectors: impl IntoIterator<Item = F>,
) -> Result<Option<Vec<Rational>>, Error> {
    let q = &RationalField { ctx: k.ctx };
    let mut pivots = std::collections::BTreeMap::<Vec<i64>, (Rational, F, Vec<Rational>)>::new();
    let reduce = |value: &mut F,
                  answer: &mut [Rational],
                  pivots: &std::collections::BTreeMap<_, (_, F, Vec<Rational>)>|
     -> Result<(), Error> {
        while let Some((powers, c)) = leading(k, value)? {
            k.check()?;
            let Some((p, basis, coords)) = pivots.get(&powers) else {
                break;
            };
            let ratio = q.divide(&c, p)?;
            *value = k.subtract(value, &k.multiply(&k.rational(&ratio), basis)?)?;
            for (sum, coordinate) in answer.iter_mut().zip(coords) {
                *sum = q.add(sum, &q.multiply(&ratio, coordinate)?)?;
            }
        }
        Ok(())
    };
    for (i, mut value) in vectors.into_iter().enumerate() {
        let mut row = vec![q.zero(); i + 1];
        reduce(&mut value, &mut row, &pivots)?;
        let Some((powers, c)) = leading(k, &value)? else {
            return Err(crate::internal("admitted exponential rates are dependent"));
        };
        for coefficient in &mut row[..i] {
            *coefficient = q.negate(coefficient)?;
        }
        row[i] = q.one();
        pivots.insert(powers, (c, value, row));
    }
    let mut answer = vec![q.zero(); pivots.len()];
    let mut target = target.clone();
    reduce(&mut target, &mut answer, &pivots)?;
    Ok(k.is_zero(&target).then_some(answer))
}

pub(super) fn in_span(level: &Lower<'_, '_>, k: &K<'_, '_>, h: &F) -> Result<bool, Error> {
    if k.is_zero(h) {
        return Ok(true);
    }
    let rates = rates(level, k)?;
    Ok(coordinates(k, h, rates.into_iter().map(|(h, _)| h))?.is_some())
}

/// Recover g in the coefficient field with Dg/g=h, when h is exact.
/// A rational span match alone is not enough: the orders of the combined
/// factors must be integers (fractional orders of common factors may cancel).
pub(super) fn exact_product(level: &Lower<'_, '_>, k: &K<'_, '_>, h: &F) -> Result<Product, Error> {
    let prior = rates(level, k)?;
    let Some(powers) = coordinates(k, h, prior.iter().map(|(rate, _)| rate.clone()))? else {
        return Ok(Product::Irrational);
    };
    rational_product(k, prior.into_iter().map(|(_, factor)| factor), &powers)
}

/// Test whether exact + c Dlog(argument) has a rational homogeneous
/// solution. The exact part must lie in the available exact rates; test
/// the rational powers jointly, as their nonintegral orders may cancel.
pub(super) fn shifted_product(
    level: &Lower<'_, '_>,
    k: &K<'_, '_>,
    exact: &F,
    log: &shifted::LogRate<'_>,
) -> Result<Product, Error> {
    if level.previous.is_none() && level.exp {
        let ratio = k.divide(exact, &level.promote(k, &level.h)?)?;
        if !k.is_constant(&ratio) {
            return Ok(Product::Irrational);
        }
        let Some(power) = k.as_rational(&ratio) else {
            k.check()?;
            return Ok(Product::Limit);
        };
        return rational_product(
            k,
            [log.argument.clone(), k.parameter(level.axis)?],
            &[log.scale.negate(), power.negate()],
        );
    }
    let prior = rates(level, k)?;
    let Some(mut powers) = coordinates(k, &k.negate(exact)?, prior.iter().map(|(h, _)| h.clone()))?
    else {
        return Ok(Product::Irrational);
    };
    powers.push(log.scale.negate());
    rational_product(
        k,
        prior
            .into_iter()
            .map(|(_, t)| t)
            .chain([log.argument.clone()]),
        &powers,
    )
}

pub(super) enum Resonance {
    None,
    Mode { index: usize, homogeneous: F },
    Limit,
}

/// Set q_j = a + j*eta. A homogeneous coefficient can exist only when
/// -q_j is in the rational span of rates in the coefficient field.
/// The new rate eta is independent of those rates, so there is at
/// most one j. At the special prime pass -eta instead; a solution then
/// identifies the maximum additional pole order.
pub(super) fn resonance(
    lower: &Lower<'_, '_>,
    a: &F,
    sign: i64,
    need_solution: bool,
    limit: usize,
) -> Result<Resonance, Error> {
    resonance_with_factor(lower, a, sign, need_solution, None, limit)
}

pub(super) fn resonance_with_factor(
    lower: &Lower<'_, '_>,
    a: &F,
    sign: i64,
    need_solution: bool,
    factor: Option<&shifted::LogRate<'_>>,
    limit: usize,
) -> Result<Resonance, Error> {
    let k = &lower.qx;
    // A large degree is safe when the input already required comparable
    // dense storage. Keep a separate cap on wholly speculative modes.
    let degree = |n: &Rational| {
        n.numerator()
            .to_i64()
            .and_then(|n| usize::try_from(n).ok())
            .filter(|&n| n <= limit.max(128))
    };
    if factor.is_none() && k.is_zero(a) {
        return Ok(Resonance::Mode {
            index: 0,
            homogeneous: k.one(),
        });
    }
    // A multiple of the new rate cannot involve any earlier exact rate.
    // This is also the entire base-field case.
    let candidate = k.divide(a, &lower.h)?;
    if k.is_constant(&candidate) {
        let Some(candidate) = k.as_rational(&candidate) else {
            k.check()?;
            return Ok(Resonance::Limit);
        };
        let index = if sign > 0 {
            candidate.negate()
        } else {
            candidate
        };
        if !index.is_integer() || index.signum() < 0 {
            return Ok(Resonance::None);
        }
        let Some(index) = degree(&index) else {
            return Ok(Resonance::Limit);
        };
        let homogeneous = if let Some(log) = factor.filter(|_| need_solution) {
            match rational_product(k, [log.argument.clone()], &[log.scale.negate()])? {
                Product::Value(value) => value,
                Product::Irrational => return Ok(Resonance::None),
                Product::Limit => return Ok(Resonance::Limit),
            }
        } else {
            k.one()
        };
        return Ok(Resonance::Mode { index, homogeneous });
    }
    if lower.previous.is_none() {
        return Ok(Resonance::None);
    }
    let prior = match &lower.previous {
        Some(level) => rates(level, k)?,
        None => vec![],
    };
    let rate = k.multiply(&lower.h, &k.integer(sign)?)?;
    let Some(mut powers) = coordinates(
        k,
        &k.negate(a)?,
        prior.iter().map(|(h, _)| h.clone()).chain([rate]),
    )?
    else {
        return Ok(Resonance::None);
    };
    let index = powers.pop().expect("coordinate of eta");
    if !index.is_integer() || index.signum() < 0 {
        return Ok(Resonance::None);
    }
    let Some(index) = degree(&index) else {
        return Ok(Resonance::Limit);
    };
    let homogeneous = if need_solution {
        let extra = factor.map(|log| {
            powers.push(log.scale.negate());
            log.argument.clone()
        });
        match rational_product(k, prior.into_iter().map(|(_, t)| t).chain(extra), &powers)? {
            Product::Value(value) => value,
            Product::Irrational => return Ok(Resonance::None),
            Product::Limit => return Ok(Resonance::Limit),
        }
    } else {
        k.one()
    };
    Ok(Resonance::Mode { index, homogeneous })
}

pub(super) enum Product {
    Value(F),
    Irrational,
    Limit,
}

/// The homogeneous equation is unchanged by a constant factor. Clear
/// the denominators of the rational powers, then require every nonconstant
/// prime multiplicity of the product to be divisible by that denominator.
pub(super) fn rational_product(
    k: &K<'_, '_>,
    factors: impl IntoIterator<Item = F>,
    powers: &[Rational],
) -> Result<Product, Error> {
    let q = &RationalField { ctx: k.ctx };
    let Some(denominator) = common_denominator(powers) else {
        return Ok(Product::Limit);
    };
    let mut value = k.one();
    for (t, n) in factors.into_iter().zip(powers) {
        let exponent = q.multiply(n, &q.integer(denominator)?)?;
        let Some(n) = exponent
            .numerator()
            .to_i64()
            .filter(|n| n.unsigned_abs() <= 128)
        else {
            return Ok(Product::Limit);
        };
        let t = if n < 0 { k.inverse(&t)? } else { t };
        value = k.multiply(&value, &pow(k, t, n.unsigned_abs())?)?;
    }
    if denominator == 1 {
        return Ok(Product::Value(value));
    }
    let mut root = k.one();
    for (poly, inverse) in [(&value.numerator, false), (&value.denominator, true)] {
        let factors = poly.factor(k.ctx.run()).map_err(crate::polynomial_error)?;
        for (factor, multiplicity) in factors.factors {
            if multiplicity % denominator as usize != 0 {
                return Ok(Product::Irrational);
            }
            let t = k.polynomial_fraction(factor, k.one().denominator)?;
            let t = if inverse { k.inverse(&t)? } else { t };
            root = k.multiply(
                &root,
                &pow(k, t, (multiplicity / denominator as usize) as u64)?,
            )?;
        }
    }
    Ok(Product::Value(root))
}

pub(super) fn common_denominator(powers: &[Rational]) -> Option<i64> {
    let gcd = |mut a: i64, mut b: i64| {
        while b != 0 {
            (a, b) = (b, a % b);
        }
        a
    };
    let mut denominator = 1;
    for n in powers {
        let d = n.denominator().to_i64().filter(|&d| d <= 128)?;
        denominator *= d / gcd(d, denominator);
        if denominator > 128 {
            return None;
        }
    }
    Some(denominator)
}

fn pow(k: &K<'_, '_>, mut t: F, mut n: u64) -> Result<F, Error> {
    let mut value = k.one();
    while n != 0 {
        if !n.is_multiple_of(2) {
            value = k.multiply(&value, &t)?;
        }
        n /= 2;
        if n != 0 {
            t = k.multiply(&t, &t)?;
        }
    }
    Ok(value)
}

//! `root_of`, `all_roots`, and `real_roots` (names proposed).

use verin_kernel::{Ctx, Error, Expr, Integer, Rational, Value};

use crate::certificates::Selection;
use crate::function::root_function;
use crate::order::ordered_roots;
use crate::reading::{expression, lambda_of, polynomial_argument};
use crate::{cache, certificates, invalid, polynomial_error};

/// `root_of(polynomial, variable, index)`: the root at `index` (from 0,
/// root order, counted with multiplicity).
pub(crate) fn root_of_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let polynomial = expression(arguments, 0, "polynomial")?;
    let variable = expression(arguments, 1, "variable")?;
    let index = match arguments.get(2) {
        Some(Value::Integer(value)) => value.clone(),
        _ => return Err(invalid("index", "the index must be an integer")),
    };
    let read = polynomial_argument(ctx, polynomial, variable)?;
    let lambda = lambda_of(ctx, &read)?;
    let root = ctx.construct(root_function(ctx)?, &[lambda, ctx.integer(index.clone())?])?;
    let output = Value::Expr(root);
    if let Some(index) = index.to_i64().and_then(|value| usize::try_from(value).ok()) {
        certificates::record(
            ctx,
            "root_of",
            arguments,
            &output,
            &read,
            Selection::Index(index),
        )?;
    }
    Ok(output)
}

/// `all_roots(polynomial, variable)`: every root, with multiplicity.
pub(crate) fn all_roots_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    roots(ctx, arguments, "all_roots", Selection::All)
}

/// `real_roots(polynomial, variable)`: the real roots, with multiplicity,
/// ascending.
pub(crate) fn real_roots_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    roots(ctx, arguments, "real_roots", Selection::Real)
}

fn roots(
    ctx: &Ctx<'_>,
    arguments: &[Value],
    name: &str,
    selection: Selection,
) -> Result<Value, Error> {
    let real_only = matches!(selection, Selection::Real);
    let polynomial = expression(arguments, 0, "polynomial")?;
    let variable = expression(arguments, 1, "variable")?;
    let recording = ctx.recording();
    // Keep the ordinary forms for small binomials. In recorded calls,
    // also prefer isolation evidence whenever the binomial itself is small,
    // independent of the multiplicity of its roots or the power of x.
    if let Some(data) = crate::reading::binomial(ctx, polynomial, variable)?
        && (real_only || !recording)
        && data.degree >= if recording { 128 } else { 65 }
    {
        let roots = crate::radicals::Binomial::new(ctx, data.q, data.degree)?;
        let mut values = Vec::new();
        let mut repeat = |value, count| -> Result<(), Error> {
            for _ in 0..count {
                ctx.check()?;
                values.push(Value::Expr(value));
            }
            Ok(())
        };
        let negative = usize::from(roots.negative_real());
        if negative != 0 {
            repeat(roots.root(ctx, 0)?, data.copies)?;
        }
        if data.zeros != 0 {
            repeat(ctx.integer(Integer::ZERO)?, data.zeros)?;
        }
        for index in negative..if real_only {
            roots.real_count()
        } else {
            data.degree
        } {
            repeat(roots.root(ctx, index)?, data.copies)?;
        }
        // This exact formula needs no isolation. In recording mode the
        // expensive generic box certificate is unavailable for this path;
        // do not claim isolation evidence without computing it.
        return Ok(Value::List(values));
    }
    let read = polynomial_argument(ctx, polynomial, variable)?;
    // The fast answers below need no isolation; recorded calls still use
    // the full path so their evidence includes the existing isolation boxes.
    if !ctx.recording()
        && let Some(roots) = small_rational_roots(ctx, read.coefficients())?
    {
        return Ok(Value::List(roots));
    }
    let factorization = read.factor(ctx.run()).map_err(polynomial_error)?;
    // Split polynomials (including spectra with repeated rational roots)
    // need neither box isolation nor cross-factor box comparisons. A
    // complete exact factorization also proves that no other roots exist.
    if !ctx.recording()
        && !factorization.factors.is_empty()
        && factorization
            .factors
            .iter()
            .all(|(factor, _)| factor.degree() == Some(1))
    {
        let mut rational = Vec::with_capacity(factorization.factors.len());
        for (factor, multiplicity) in &factorization.factors {
            ctx.run().check()?;
            rational.push((
                Rational::new(
                    factor.coefficient(0).negate(),
                    factor.coefficient(1),
                    ctx.run(),
                )?,
                *multiplicity,
            ));
        }
        rational.sort_unstable_by(|(a, _), (b, _)| a.cmp(b));
        let mut values = Vec::with_capacity(rational.iter().map(|(_, n)| n).sum());
        for (value, n) in rational {
            values.extend(std::iter::repeat_n(Value::Expr(ctx.rational(value)?), n));
        }
        return Ok(Value::List(values));
    }
    // With only one irreducible factor, all of its indices already name
    // roots in the required order. Comparing or isolating the non-real
    // roots is only necessary to merge factors or to produce evidence.
    if !ctx.recording()
        && let [(factor, multiplicity)] = factorization.factors.as_slice()
    {
        let count = if real_only {
            cache::with_real(ctx, factor, <[_]>::len)?
        } else {
            factor.degree().unwrap_or(0)
        };
        cache::remember_irreducible(factor);
        let function = root_function(ctx)?;
        let lambda = lambda_of(ctx, factor)?;
        let mut values = Vec::with_capacity(count * multiplicity);
        for index in 0..count {
            ctx.run().check()?;
            let index = ctx.integer(Integer::from_i64(index as i64))?;
            let root = Value::Expr(ctx.construct(function, &[lambda, index])?);
            values.extend(std::iter::repeat_n(root, *multiplicity));
        }
        return Ok(Value::List(values));
    }
    let ordered = ordered_roots(ctx, &factorization.factors)?;
    let function = root_function(ctx)?;
    let mut lambdas: Vec<Option<Expr>> = vec![None; factorization.factors.len()];
    let mut values = Vec::with_capacity(ordered.roots.len());
    for entry in &ordered.roots {
        let factor = &factorization.factors[entry.factor].0;
        if real_only && entry.index >= cache::isolation(ctx, factor)?.real.len() {
            continue;
        }
        let lambda = match lambdas[entry.factor] {
            Some(lambda) => lambda,
            None => {
                cache::remember_irreducible(factor);
                let lambda = lambda_of(ctx, factor)?;
                lambdas[entry.factor] = Some(lambda);
                lambda
            }
        };
        let index = ctx.integer(Integer::from_i64(entry.index as i64))?;
        values.push(Value::Expr(ctx.construct(function, &[lambda, index])?));
    }
    let output = Value::List(values);
    certificates::record(ctx, name, arguments, &output, &read, selection)?;
    Ok(output)
}

/// Linear roots and rational roots of small quadratics are exact from the
/// coefficients alone. The primitive polynomial has positive leading
/// coefficient, so the minus root is first, even for scaled input.
fn small_rational_roots(
    ctx: &Ctx<'_>,
    coefficients: &[Integer],
) -> Result<Option<Vec<Value>>, Error> {
    let root = |num: Integer, den: Integer| {
        ctx.rational(Rational::new(num, den, ctx.run())?)
            .map(Value::Expr)
    };
    match coefficients {
        [c, a] => Ok(Some(vec![root(c.negate(), a.clone())?])),
        [c, b, a] => {
            let (Some(a0), Some(b0), Some(c0)) = (a.to_i64(), b.to_i64(), c.to_i64()) else {
                return Ok(None);
            };
            let (a0, b0, c0) = (i128::from(a0), i128::from(b0), i128::from(c0));
            let Some(discriminant) = (a0 * c0)
                .checked_mul(4)
                .and_then(|four_ac| (b0 * b0).checked_sub(four_ac))
                .and_then(|d| u64::try_from(d).ok())
            else {
                return Ok(None);
            };
            let square_root = discriminant.isqrt();
            if square_root * square_root != discriminant {
                return Ok(None);
            }
            let square_root = Integer::from_u64(square_root);
            let denominator = a.shift_left(1);
            let numerator = b.negate();
            let low = root(numerator.subtract(&square_root), denominator.clone())?;
            let high = if square_root.is_zero() {
                low.clone()
            } else {
                root(numerator.add(&square_root), denominator)?
            };
            Ok(Some(vec![low, high]))
        }
        _ => Ok(None),
    }
}

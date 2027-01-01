//! Reading conditions of the engine as statements about integer polynomials.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, Integer, NodeView, Rational};
use verin_polynomials::{Monomial, PolynomialError};

use crate::counted;
use crate::formula::Formula;
use crate::limits::{Limits, Stop, Work};
use crate::polynomial::{self, ORDER, Polynomial};
use crate::sign_set::SignSet;
use crate::statement::Statement;

/// Largest absolute value of an exponent that is written out.
const MAXIMUM_EXPONENT: u32 = 64;
/// Largest number of terms of a polynomial that is written out.
const MAXIMUM_TERMS: usize = 20_000;
/// Largest total degree of a polynomial that is written out: nested powers
/// multiply their exponents, and a later step lists all coefficients.
const MAXIMUM_DEGREE: u64 = 4_096;

/// A rational function with the conditions under which the expression it was
/// read from is defined. Nothing is canceled, so no pole is lost.
struct Fraction {
    numerator: Polynomial,
    denominator: Polynomial,
    defined: Vec<Formula>,
}

/// `condition` as a statement about `variables`, in this order; `None` when it
/// is no combination of comparisons of rational functions with rational
/// coefficients in them, or when a variable isn't a symbol whose domain is
/// `Reals`. A symbol with a smaller domain is refused: a real solution need not
/// lie in it.
pub fn read_condition(
    ctx: &Ctx<'_>,
    condition: Expr,
    variables: &[Expr],
) -> Result<Option<Statement>, Error> {
    for &variable in variables {
        if !is_real_symbol(ctx, variable)? {
            return Ok(None);
        }
    }
    statement(ctx, ctx.force(condition)?, variables)
}

fn is_real_symbol(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    let NodeView::Symbol(id) = ctx.view(e)? else {
        return Ok(false);
    };
    let Some(domain) = ctx.symbol_definition(id)?.domain else {
        return Ok(false);
    };
    Ok(match ctx.view(domain)? {
        NodeView::Call {
            function,
            arguments: [],
        } => ctx
            .registry()
            .function_descriptor(function)
            .is_some_and(|descriptor| descriptor.name == "Reals"),
        _ => false,
    })
}

/// The same for an operation that counts its work.
fn affordable(result: Result<Polynomial, Stop>) -> Result<Option<Polynomial>, Error> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(Stop::Error(error)) => readable(Err(error)),
        Err(Stop::Limit(_)) => Ok(None),
    }
}

/// An interrupt is an error; anything else means "not readable".
fn readable<T>(result: Result<T, PolynomialError>) -> Result<Option<T>, Error> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(PolynomialError::Interrupted(interrupt)) => Err(interrupt.into()),
        Err(_) => Ok(None),
    }
}

fn statement(
    ctx: &Ctx<'_>,
    condition: Expr,
    variables: &[Expr],
) -> Result<Option<Statement>, Error> {
    ctx.check()?;
    let (function, arguments) = match ctx.view(condition)? {
        NodeView::Call {
            function,
            arguments,
        } => (function, arguments),
        NodeView::Guarded { value, conditions } => {
            // Defined where the guards hold, and only there.
            let Some(mut result) = statement(ctx, value, variables)? else {
                return Ok(None);
            };
            for &guard in conditions {
                let Some(guard) = statement(ctx, guard, variables)? else {
                    return Ok(None);
                };
                result = Statement {
                    defined: Formula::all(vec![result.defined, guard.holds.clone()]),
                    holds: Formula::all(vec![result.holds, guard.holds]),
                };
            }
            return Ok(Some(result));
        }
        _ => return Ok(None),
    };
    let is = |builtin: BuiltinFunction| function == builtin.id();
    if is(BuiltinFunction::True) || is(BuiltinFunction::False) {
        return Ok(Some(Statement {
            defined: Formula::True,
            holds: Formula::from_bool(is(BuiltinFunction::True)),
        }));
    }
    let relations = [
        (BuiltinFunction::Equal, SignSet::ZERO),
        (BuiltinFunction::NotEqual, SignSet::NONZERO),
        (BuiltinFunction::Less, SignSet::NEGATIVE),
        (BuiltinFunction::LessOrEqual, SignSet::NONPOSITIVE),
        (BuiltinFunction::Greater, SignSet::POSITIVE),
        (BuiltinFunction::GreaterOrEqual, SignSet::NONNEGATIVE),
    ];
    if let (Some((_, signs)), &[left, right]) = (
        relations.iter().find(|(builtin, _)| is(*builtin)),
        arguments,
    ) {
        return comparison(ctx, left, right, *signs, variables);
    }
    let conjunction = is(BuiltinFunction::And);
    let implication = is(BuiltinFunction::Implies) && arguments.len() == 2;
    if !conjunction && !implication && !is(BuiltinFunction::Or) && !is(BuiltinFunction::Not) {
        return Ok(None);
    }
    let mut parts = Vec::with_capacity(arguments.len());
    for &argument in arguments {
        let Some(part) = statement(ctx, argument, variables)? else {
            return Ok(None);
        };
        parts.push(part);
    }
    if is(BuiltinFunction::Not) {
        return Ok(match parts.as_slice() {
            [part] => Some(part.negate()),
            _ => None,
        });
    }
    if implication {
        parts[0] = parts[0].negate();
    }
    let mut parts = parts.into_iter();
    let Some(mut result) = parts.next() else {
        return Ok(None);
    };
    for part in parts {
        result = if conjunction {
            result.and(&part)
        } else {
            result.or(&part)
        };
    }
    Ok(Some(result))
}

fn comparison(
    ctx: &Ctx<'_>,
    left: Expr,
    right: Expr,
    signs: SignSet,
    variables: &[Expr],
) -> Result<Option<Statement>, Error> {
    let (Some(left), Some(right)) = (
        fraction(ctx, left, variables)?,
        fraction(ctx, right, variables)?,
    ) else {
        return Ok(None);
    };
    let minus = Fraction {
        numerator: right.numerator.negate(),
        ..right
    };
    let Some(difference) = add(ctx, left, minus)? else {
        return Ok(None);
    };
    let sign = Statement::sign_of_fraction(
        &difference.numerator,
        &difference.denominator,
        signs,
        ctx.run(),
    );
    let Some(sign) = readable(sign)? else {
        return Ok(None);
    };
    // The product of the denominators is zero exactly where one of them is,
    // and a base with a negative exponent counts as one.
    let mut defined = difference.defined;
    defined.push(sign.defined);
    let defined = Formula::all(defined);
    Ok(Some(Statement {
        holds: Formula::all(vec![defined.clone(), sign.holds]),
        defined,
    }))
}

fn add(ctx: &Ctx<'_>, left: Fraction, right: Fraction) -> Result<Option<Fraction>, Error> {
    let (numerator, denominator) = if left.denominator == right.denominator {
        let sum = left.numerator.add(&right.numerator);
        (readable(sum)?, Some(left.denominator.clone()))
    } else {
        let work = Work::new(ctx.run(), &Limits::default());
        let sum = || -> Result<Polynomial, Stop> {
            let first = counted::multiply(&left.numerator, &right.denominator, &work)?;
            let second = counted::multiply(&right.numerator, &left.denominator, &work)?;
            Ok(first.add(&second)?)
        };
        let product = counted::multiply(&left.denominator, &right.denominator, &work);
        (affordable(sum())?, affordable(product)?)
    };
    let (Some(numerator), Some(denominator)) = (numerator, denominator) else {
        return Ok(None);
    };
    let mut defined = left.defined;
    defined.extend(right.defined);
    Ok(bounded(Fraction {
        numerator,
        denominator,
        defined,
    }))
}

fn multiply(ctx: &Ctx<'_>, left: Fraction, right: Fraction) -> Result<Option<Fraction>, Error> {
    let work = Work::new(ctx.run(), &Limits::default());
    let numerator = counted::multiply(&left.numerator, &right.numerator, &work);
    let denominator = counted::multiply(&left.denominator, &right.denominator, &work);
    let (numerator, denominator) = (affordable(numerator)?, affordable(denominator)?);
    let (Some(numerator), Some(denominator)) = (numerator, denominator) else {
        return Ok(None);
    };
    let mut defined = left.defined;
    defined.extend(right.defined);
    Ok(bounded(Fraction {
        numerator,
        denominator,
        defined,
    }))
}

fn bounded(value: Fraction) -> Option<Fraction> {
    let fits = [&value.numerator, &value.denominator].iter().all(|p| {
        p.terms().len() <= MAXIMUM_TERMS && p.total_degree().unwrap_or(0) <= MAXIMUM_DEGREE
    });
    fits.then_some(value)
}

fn number(value: &Rational, count: usize) -> Fraction {
    Fraction {
        numerator: polynomial::constant(count, value.numerator().clone()),
        denominator: polynomial::constant(count, value.denominator().clone()),
        defined: Vec::new(),
    }
}

fn fraction(ctx: &Ctx<'_>, e: Expr, variables: &[Expr]) -> Result<Option<Fraction>, Error> {
    ctx.check()?;
    let count = variables.len();
    if let Some(index) = variables.iter().position(|&variable| variable == e) {
        let monomial = Monomial::one(count).with_exponent(index, 1);
        let numerator = readable(Polynomial::new(
            count,
            ORDER,
            vec![(monomial, Integer::ONE)],
        ))?;
        return Ok(numerator.map(|numerator| Fraction {
            numerator,
            denominator: polynomial::one(count),
            defined: Vec::new(),
        }));
    }
    let (function, arguments) = match ctx.view(e)? {
        NodeView::Integer(value) => {
            return Ok(Some(number(&Rational::from_integer(value.clone()), count)));
        }
        NodeView::Rational(value) => return Ok(Some(number(value, count))),
        NodeView::Guarded { value, conditions } => {
            let Some(mut result) = fraction(ctx, value, variables)? else {
                return Ok(None);
            };
            for &guard in conditions {
                let Some(guard) = statement(ctx, guard, variables)? else {
                    return Ok(None);
                };
                result.defined.push(guard.holds);
            }
            return Ok(Some(result));
        }
        NodeView::Call {
            function,
            arguments,
        } => (function, arguments),
        _ => return Ok(None),
    };
    if function == BuiltinFunction::Power.id() {
        let &[base, exponent] = arguments else {
            return Ok(None);
        };
        return power(ctx, base, exponent, variables);
    }
    let is_sum = function == BuiltinFunction::Add.id();
    if !is_sum && function != BuiltinFunction::Multiply.id() {
        return Ok(None);
    }
    let neutral = Rational::from_integer(if is_sum { Integer::ZERO } else { Integer::ONE });
    let mut result = number(&neutral, count);
    for &argument in arguments {
        let Some(part) = fraction(ctx, argument, variables)? else {
            return Ok(None);
        };
        let next = if is_sum {
            add(ctx, result, part)?
        } else {
            multiply(ctx, result, part)?
        };
        let Some(next) = next else {
            return Ok(None);
        };
        result = next;
    }
    Ok(Some(result))
}

fn power(
    ctx: &Ctx<'_>,
    base: Expr,
    exponent: Expr,
    variables: &[Expr],
) -> Result<Option<Fraction>, Error> {
    let NodeView::Integer(exponent) = ctx.view(exponent)? else {
        return Ok(None);
    };
    let Some(exponent) = exponent.to_i64() else {
        return Ok(None);
    };
    let size = match u32::try_from(exponent.unsigned_abs()) {
        Ok(size) if size <= MAXIMUM_EXPONENT => size,
        _ => return Ok(None),
    };
    let Some(base) = fraction(ctx, base, variables)? else {
        return Ok(None);
    };
    let count = variables.len();
    let mut result = number(&Rational::ONE, count);
    for _ in 0..size {
        let factor = Fraction {
            numerator: base.numerator.clone(),
            denominator: base.denominator.clone(),
            defined: Vec::new(),
        };
        match multiply(ctx, result, factor)? {
            Some(next) => result = next,
            None => return Ok(None),
        }
    }
    result.defined = base.defined;
    if exponent < 0 {
        // The old denominator must not vanish either; it turns upstairs.
        let run = ctx.run();
        for p in [&base.numerator, &base.denominator] {
            match readable(Formula::sign(p, SignSet::NONZERO, run))? {
                Some(nonzero) => result.defined.push(nonzero),
                None => return Ok(None),
            }
        }
        std::mem::swap(&mut result.numerator, &mut result.denominator);
    }
    Ok(Some(result))
}

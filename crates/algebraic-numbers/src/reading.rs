//! Polynomials between expressions and `IntegerPolynomial`: the anonymous
//! function `#1 ↦ p(#1)` of a root node, and user polynomials in a symbol.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, Integer, NodeView, Rational, Value};
use verin_polynomials::IntegerPolynomial;

use crate::invalid;

#[path = "../../polynomials/src/dense_budget.rs"]
mod budget;

/// The coefficients (constant term first) of `e`, an expanded polynomial in
/// `variable` with rational coefficients; `None` when it is not one.
pub(crate) fn coefficients(
    ctx: &Ctx<'_>,
    e: Expr,
    variable: Expr,
) -> Result<Option<Vec<Rational>>, Error> {
    let terms: &[Expr] = match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Add.id() => arguments,
        _ => std::slice::from_ref(&e),
    };
    let mut result: Vec<Rational> = Vec::new();
    for &term in terms {
        let Some((power, coefficient)) = monomial(ctx, term, variable)? else {
            return Ok(None);
        };
        if power >= budget::MAX_SLOTS {
            return Err(Error::new(
                verin_kernel::ErrorKind::SolutionNotFound,
                "the root polynomial exceeds the dense coefficient budget",
            ));
        }
        if result.len() <= power {
            result.resize(power + 1, Rational::ZERO);
        }
        result[power] = result[power].add(&coefficient, ctx.run())?;
    }
    Ok(Some(result))
}

/// Sparse root data for a nonzero multiple of `x^zeros * (x^degree-q)^copies`.
/// Keep the multiplicities outside the polynomial so reading a product or
/// power does not require expanding it or allocating dense coefficients.
pub(crate) struct SparseBinomial {
    pub zeros: usize,
    pub degree: usize,
    pub q: Rational,
    pub copies: usize,
}

pub(crate) fn binomial(
    ctx: &Ctx<'_>,
    polynomial: Expr,
    variable: Expr,
) -> Result<Option<SparseBinomial>, Error> {
    let mut pending = vec![(polynomial, 1usize)];
    let mut zeros = 0usize;
    let mut roots = None;
    while let Some((e, multiplicity)) = pending.pop() {
        ctx.check()?;
        if let Some((power, coefficient)) = monomial(ctx, e, variable)? {
            if coefficient.is_zero() {
                return Ok(None);
            }
            let Some(total) = power
                .checked_mul(multiplicity)
                .and_then(|n| zeros.checked_add(n))
            else {
                return Ok(None);
            };
            zeros = total;
            continue;
        }
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(e)?
        else {
            return Ok(None);
        };
        if function == BuiltinFunction::Multiply.id() {
            pending.extend(arguments.iter().map(|&factor| (factor, multiplicity)));
        } else if function == BuiltinFunction::Power.id()
            && let [base, exponent] = *arguments
            && let NodeView::Integer(exponent) = ctx.view(exponent)?
            && let Some(n) = exponent
                .to_i64()
                .and_then(|n| usize::try_from(n).ok())
                .filter(|&n| n != 0)
            && let Some(total) = multiplicity.checked_mul(n)
        {
            pending.push((base, total));
        } else if function == BuiltinFunction::Add.id()
            && roots.is_none()
            && (2..=3).contains(&arguments.len())
        {
            let mut terms = Vec::with_capacity(arguments.len());
            for &term in arguments {
                let Some((exponent, coefficient)) = monomial(ctx, term, variable)? else {
                    return Ok(None);
                };
                if coefficient.is_zero() {
                    return Ok(None);
                }
                terms.push((exponent, coefficient));
            }
            terms.sort_unstable_by_key(|t| t.0);
            let (offset, degree, q, copies) = match terms.as_slice() {
                [(lo, c), (hi, a)] if lo < hi => {
                    (*lo, hi - lo, c.negate().divide(a, ctx.run())?, multiplicity)
                }
                [(lo, c), (mid, b), (hi, a)] if lo < mid && mid < hi && mid - lo == hi - mid => {
                    // A scaled square, checked by b² = 4ac.
                    let twice_a = a.add(a, ctx.run())?;
                    let twice_c = c.add(c, ctx.run())?;
                    if b.multiply(b, ctx.run())? != twice_a.multiply(&twice_c, ctx.run())? {
                        return Ok(None);
                    }
                    let Some(copies) = multiplicity.checked_mul(2) else {
                        return Ok(None);
                    };
                    (
                        *lo,
                        hi - mid,
                        b.negate().divide(&twice_a, ctx.run())?,
                        copies,
                    )
                }
                _ => return Ok(None),
            };
            let Some(total) = offset
                .checked_mul(multiplicity)
                .and_then(|n| zeros.checked_add(n))
            else {
                return Ok(None);
            };
            zeros = total;
            roots = Some((degree, q, copies));
        } else {
            return Ok(None);
        }
    }
    let Some((degree, q, copies)) = roots else {
        return Ok(None);
    };
    // Limit storage even when the sparse path doesn't allocate coefficients.
    if !degree
        .checked_mul(copies)
        .and_then(|n| n.checked_add(zeros))
        .is_some_and(|n| n <= budget::MAX_SLOTS)
    {
        return Err(Error::new(
            verin_kernel::ErrorKind::SolutionNotFound,
            "the root list exceeds the polynomial storage budget",
        ));
    }
    Ok(Some(SparseBinomial {
        zeros,
        degree,
        q,
        copies,
    }))
}

/// `(k, c)` for `c · variable^k`, the coefficient possibly a product of
/// several numbers: construction folds them, but keeps numbers apart when
/// their product would exceed its exact budget.
fn monomial(ctx: &Ctx<'_>, term: Expr, variable: Expr) -> Result<Option<(usize, Rational)>, Error> {
    if let Some(value) = number(ctx, term)? {
        return Ok(Some((0, value)));
    }
    if let Some(power) = variable_power(ctx, term, variable)? {
        return Ok(Some((power, Rational::ONE)));
    }
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(term)?
    else {
        return Ok(None);
    };
    if function != BuiltinFunction::Multiply.id() {
        return Ok(None);
    }
    let mut coefficient = Rational::ONE;
    let mut found = None;
    for &factor in arguments {
        if let Some(value) = number(ctx, factor)? {
            coefficient = coefficient.multiply(&value, ctx.run())?;
        } else if found.is_none()
            && let Some(power) = variable_power(ctx, factor, variable)?
        {
            found = Some(power);
        } else {
            return Ok(None);
        }
    }
    Ok(Some((found.unwrap_or(0), coefficient)))
}

fn number(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Rational>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(value) => Some(Rational::from_integer(value.clone())),
        NodeView::Rational(value) => Some(value.clone()),
        _ => None,
    })
}

fn variable_power(ctx: &Ctx<'_>, e: Expr, variable: Expr) -> Result<Option<usize>, Error> {
    if e == variable {
        return Ok(Some(1));
    }
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
        && function == BuiltinFunction::Power.id()
        && arguments[0] == variable
        && let NodeView::Integer(exponent) = ctx.view(arguments[1])?
        && let Some(exponent) = exponent.to_i64()
        && (0..=u32::MAX as i64).contains(&exponent)
    {
        return Ok(Some(exponent as usize));
    }
    Ok(None)
}

/// The primitive integer polynomial with positive leading coefficient
/// proportional to these rational coefficients.
pub(crate) fn integer_form(
    ctx: &Ctx<'_>,
    coefficients: &[Rational],
) -> Result<IntegerPolynomial, Error> {
    let run = ctx.run();
    let mut denominator = Integer::ONE;
    for value in coefficients {
        let divisor = denominator.gcd(value.denominator(), run)?;
        let (quotient, _) = denominator.divide_floor(&divisor, run)?;
        denominator = quotient.multiply(value.denominator(), run)?;
    }
    let mut integers = Vec::with_capacity(coefficients.len());
    for value in coefficients {
        let (factor, _) = denominator.divide_floor(value.denominator(), run)?;
        integers.push(value.numerator().multiply(&factor, run)?);
    }
    let polynomial = IntegerPolynomial::new(integers).primitive_part(run)?;
    Ok(if polynomial.leading_coefficient().is_negative() {
        polynomial.negate()
    } else {
        polynomial
    })
}

/// The polynomial of a root node's first argument, `#1 ↦ p(#1)`.
pub(crate) fn lambda_polynomial(
    ctx: &Ctx<'_>,
    lambda: Expr,
) -> Result<Option<Vec<Rational>>, Error> {
    let NodeView::Lambda { arity: 1, body } = ctx.view(lambda)? else {
        return Ok(None);
    };
    coefficients(ctx, body, ctx.slot(0)?)
}

/// `#1 ↦ Σ c_k #1^k`.
pub(crate) fn lambda_of(ctx: &Ctx<'_>, polynomial: &IntegerPolynomial) -> Result<Expr, Error> {
    ctx.lambda(1, polynomial_in(ctx, polynomial, ctx.slot(0)?)?)
}

pub(crate) fn polynomial_in(
    ctx: &Ctx<'_>,
    polynomial: &IntegerPolynomial,
    slot: Expr,
) -> Result<Expr, Error> {
    let mut terms = Vec::with_capacity(polynomial.coefficients().len());
    for (power, coefficient) in polynomial.coefficients().iter().enumerate() {
        if coefficient.is_zero() {
            continue;
        }
        let variable_power = match power {
            0 => None,
            1 => Some(slot),
            _ => Some(ctx.power(slot, ctx.integer(Integer::from_i64(power as i64))?)?),
        };
        let constant = ctx.integer(coefficient.clone())?;
        terms.push(match variable_power {
            None => constant,
            Some(part) => ctx.multiply(constant, part)?,
        });
    }
    ctx.construct_builtin(BuiltinFunction::Add, &terms)
}

/// The expression argument at `index`.
pub(crate) fn expression(arguments: &[Value], index: usize, name: &str) -> Result<Expr, Error> {
    match arguments.get(index) {
        Some(Value::Expr(e)) => Ok(*e),
        _ => Err(invalid(name, format!("{name} must be an expression"))),
    }
}

/// A polynomial argument read in `variable` (expanded first when needed),
/// as a primitive integer polynomial; raises when it is not a nonconstant
/// polynomial with rational coefficients.
pub(crate) fn polynomial_argument(
    ctx: &Ctx<'_>,
    polynomial: Expr,
    variable: Expr,
) -> Result<IntegerPolynomial, Error> {
    let found = match coefficients(ctx, polynomial, variable)? {
        Some(found) => Some(found),
        None => match verin_algebra::rational_scoped_coefficients(ctx, polynomial, variable)? {
            Some(found) => Some(found),
            None => match ctx.call_named("expand", &[Value::Expr(polynomial)])? {
                Value::Expr(expanded) => coefficients(ctx, expanded, variable)?,
                _ => None,
            },
        },
    };
    let Some(found) = found else {
        return Err(invalid(
            "polynomial",
            "expected a polynomial in the variable with rational coefficients",
        ));
    };
    let polynomial = integer_form(ctx, &found)?;
    if polynomial.degree().unwrap_or(0) == 0 {
        return Err(invalid(
            "polynomial",
            "a constant polynomial has no roots to index",
        ));
    }
    Ok(polynomial)
}

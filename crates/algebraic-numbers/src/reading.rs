//! Polynomials between expressions and `IntegerPolynomial`: the anonymous
//! function `#1 ↦ p(#1)` of a root node, and user polynomials in a symbol.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, Integer, NodeView, Rational, Value};
use verin_polynomials::IntegerPolynomial;

use crate::invalid;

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
        if result.len() <= power {
            result.resize(power + 1, Rational::ZERO);
        }
        result[power] = result[power].add(&coefficient, ctx.run())?;
    }
    Ok(Some(result))
}

/// Read a two-term polynomial without allocating one coefficient per power.
pub(crate) fn binomial(
    ctx: &Ctx<'_>,
    polynomial: Expr,
    variable: Expr,
) -> Result<Option<(usize, Rational)>, Error> {
    let NodeView::Call {
        function,
        arguments: &[first, second],
    } = ctx.view(polynomial)?
    else {
        return Ok(None);
    };
    if function != BuiltinFunction::Add.id() {
        return Ok(None);
    }
    let (Some(a), Some(b)) = (
        monomial(ctx, first, variable)?,
        monomial(ctx, second, variable)?,
    ) else {
        return Ok(None);
    };
    let ((constant_degree, constant), (degree, leading)) = if a.0 == 0 { (a, b) } else { (b, a) };
    if constant_degree != 0 || constant.is_zero() || leading.is_zero() || degree < 65 {
        return Ok(None);
    }
    Ok(Some((
        degree,
        constant.negate().divide(&leading, ctx.run())?,
    )))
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

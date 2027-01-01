//! The statements of this module for an [`Equation`] and its initial values,
//! read from expressions.

use verin_kernel::{BuiltinFunction as F, Error, Expr, Rational};
use verin_polynomials::RationalPolynomial;

use super::RationalFunction;
use super::autonomous::{Behavior, behavior};
use super::existence::{
    LinearInterval, Plane, Rectangle, Slope, in_y_alone, linear_interval, moved, rectangle,
};
use crate::build;
use crate::field::{ConstantField, Field, Fraction, FunctionField, ParameterField};
use crate::initial_data::PointValue;
use crate::linear;
use crate::polynomial::Polynomial;
use crate::problem::{Equation, Solver};
use crate::reading::{self, Constant, Constants, Parameters, Reader};

/// What is proved about the solution with the data. Each part that is there
/// says that exactly one solution exists on its interval.
#[derive(Clone, Debug, Default)]
pub struct Existence {
    /// For a linear equation.
    pub interval: Option<LinearInterval>,
    /// For `y' = f(x, y)`, with the slope in the coordinates of the point.
    pub rectangle: Option<(Slope, Rectangle)>,
    /// For `y' = p(y)`.
    pub behavior: Option<Behavior>,
}

impl Existence {
    pub fn is_unique(&self) -> bool {
        self.interval.is_some() || self.rectangle.is_some() || self.behavior.is_some()
    }
}

/// The initial point and values `y, …, y⁽ⁿ⁻¹⁾` there, when they are rational
/// numbers and complete.
fn initial_point(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    data: &[PointValue],
) -> Result<Option<(Rational, Vec<Rational>)>, Error> {
    let ctx = solver.ctx;
    let Some(first) = data.first() else {
        return Ok(None);
    };
    if data.len() != equation.order() || data.iter().any(|point| point.at != first.at) {
        return Ok(None);
    }
    let Some(at) = build::rational_value(ctx, first.at)? else {
        return Ok(None);
    };
    let mut values = Vec::with_capacity(data.len());
    for order in 0..data.len() {
        let Some(point) = data.iter().find(|point| point.order == order) else {
            return Ok(None);
        };
        match build::rational_value(ctx, point.value)? {
            Some(value) => values.push(value),
            None => return Ok(None),
        }
    }
    Ok(Some((at, values)))
}

/// What the theorems say for real `x` and `y` and rational data.
pub fn existence(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    data: &[PointValue],
) -> Result<Existence, Error> {
    let ctx = solver.ctx;
    let mut found = Existence::default();
    if !equation.is_real(ctx)? || equation.order() == 0 {
        return Ok(found);
    }
    let Some((at, values)) = initial_point(solver, equation, data)? else {
        return Ok(found);
    };
    // Conditions of another kind than `e ≠ 0` can fail next to the point.
    let mut divisors = Vec::new();
    build::divisors(ctx, equation.left, &mut divisors)?;
    for &condition in &equation.conditions {
        match build::arguments_of(ctx, condition, F::NotEqual)? {
            Some(&[a, b]) => divisors.push(build::subtract(ctx, a, b)?),
            _ => return Ok(found),
        }
    }
    if let Some((coefficients, right)) = linear::coefficients(solver, equation)? {
        found.interval =
            linear_statement(solver, equation.x, &coefficients, right, &divisors, &at)?;
    }
    if equation.order() == 1 {
        first_order_statement(solver, equation, &divisors, &at, &values[0], &mut found)?;
    }
    Ok(found)
}

fn linear_statement(
    solver: &Solver<'_, '_>,
    x: Expr,
    coefficients: &[Expr],
    right: Expr,
    divisors: &[Expr],
    at: &Rational,
) -> Result<Option<LinearInterval>, Error> {
    let ctx = solver.ctx;
    let mut all = coefficients.to_vec();
    all.push(right);
    all.extend_from_slice(divisors);
    let Some(parameters) = reading::parameters(ctx, x, &all)? else {
        return Ok(None);
    };
    if !parameters.expressions.is_empty() {
        return Ok(None);
    }
    let k = ParameterField::new(ctx, 0);
    let f = FunctionField::new(&k);
    let reader = Reader::new(&f, x, &parameters)?;
    let mut read = Vec::with_capacity(all.len());
    for e in &all {
        match rational_function(&k, &reader.read(*e)?) {
            Some(value) => read.push(value),
            None => return Ok(None),
        }
    }
    let excluded: Vec<RationalPolynomial> = read
        .split_off(coefficients.len() + 1)
        .into_iter()
        .map(|divisor| divisor.numerator)
        .collect();
    let Some(right) = read.pop() else {
        return Ok(None);
    };
    if read.last().is_none_or(RationalFunction::is_zero) {
        return Ok(None);
    }
    linear_interval(ctx, &read, &right, &excluded, at)
}

/// A rational function without parameters, over `ℚ`.
pub fn rational_function(
    k: &Constants<'_, '_>,
    a: &Fraction<Constant>,
) -> Option<RationalFunction> {
    let read = |p: &Polynomial<Constant>| -> Option<RationalPolynomial> {
        p.coefficients()
            .iter()
            .map(|c| k.rational_value(c))
            .collect::<Option<Vec<_>>>()
            .map(RationalPolynomial::new)
    };
    Some(RationalFunction {
        numerator: read(&a.numerator)?,
        denominator: read(&a.denominator)?,
    })
}

/// `y' = f(x, y)` from an equation that is linear in `y'`.
fn first_order_statement(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    divisors: &[Expr],
    at: &Rational,
    value: &Rational,
    found: &mut Existence,
) -> Result<(), Error> {
    let ctx = solver.ctx;
    let highest = equation.highest();
    let lead = build::derivative(ctx, equation.left, highest)?;
    let zero = build::integer(ctx, 0)?;
    let Some(rest) = build::substitute(ctx, equation.left, &[(highest, zero)])? else {
        return Ok(());
    };
    if build::mentions(ctx, lead, highest)? {
        return Ok(());
    }
    let mut divisors = divisors.to_vec();
    let mut guards = Vec::new();
    let lead = build::unguard(ctx, lead, &mut guards)?;
    let rest = build::unguard(ctx, rest, &mut guards)?;
    for guard in guards {
        match build::arguments_of(ctx, guard, F::NotEqual)? {
            Some(&[a, b]) => divisors.push(build::subtract(ctx, a, b)?),
            _ => return Ok(()),
        }
    }
    // `y` is the only parameter.
    let mut all = vec![lead, rest];
    all.extend_from_slice(&divisors);
    let Some(known) = reading::parameters(ctx, equation.x, &all)? else {
        return Ok(());
    };
    if known.expressions.iter().any(|e| *e != equation.y()) {
        return Ok(());
    }
    let parameters = Parameters {
        expressions: vec![equation.y()],
    };
    let k = ParameterField::new(ctx, 1);
    let f = FunctionField::new(&k);
    let reader = Reader::new(&f, equation.x, &parameters)?;
    // The equation must be defined at the point, and with it nearby.
    let point = [
        (equation.x, build::rational(ctx, at)?),
        (equation.y(), build::rational(ctx, value)?),
    ];
    for &e in divisors.iter().chain([&lead]) {
        let Some(there) = build::substitute(ctx, e, &point)? else {
            return Ok(());
        };
        if !build::decide(ctx, build::nonzero(ctx, there)?)?.proved() {
            return Ok(());
        }
    }
    let mut nonzero = Vec::with_capacity(divisors.len() + 1);
    for &e in divisors.iter().chain([&lead]) {
        // A zero of the numerator alone: a pole of a divisor is a zero of
        // one of the others.
        let Some((above, _)) = planes(&f, &reader.read(e)?)? else {
            return Ok(());
        };
        nonzero.push(above);
    }
    let lead = reader.read(lead)?;
    if f.is_zero(&lead) {
        return Ok(());
    }
    let slope = f.negate(&f.divide(&reader.read(rest)?, &lead)?)?;
    let Some((above, below)) = planes(&f, &slope)? else {
        return Ok(());
    };
    // `f(x, y) = p(y)` without a denominator, and nothing that could
    // vanish: then the solution is described for all time.
    let is_everywhere = nonzero
        .iter()
        .all(|p| p.keys().all(|exponents| *exponents == (0, 0)));
    if is_everywhere
        && let (Some(p), Some(q)) = (in_y_alone(&above), in_y_alone(&below))
        && q.degree() == Some(0)
    {
        let inverse = q.coefficient(0).reciprocal()?;
        found.behavior = Some(behavior(ctx, &p.scale(&inverse, ctx.run())?, value)?);
    }
    let slope = Slope {
        above: moved(ctx, &above, at, value)?,
        below: moved(ctx, &below, at, value)?,
        nonzero: nonzero
            .iter()
            .map(|p| moved(ctx, p, at, value))
            .collect::<Result<_, _>>()?,
    };
    found.rectangle = rectangle(ctx, &slope)?.map(|rectangle| (slope, rectangle));
    Ok(())
}

/// The numerator and the denominator of a fraction in `x` over `ℚ(y)` as
/// polynomials in both; `None` above a size.
fn planes(
    f: &FunctionField<'_, Constants<'_, '_>>,
    a: &Fraction<Constant>,
) -> Result<Option<(Plane, Plane)>, Error> {
    let k = f.constants;
    // A common denominator of all coefficients, a polynomial in y.
    let mut common = k.one();
    for c in a
        .numerator
        .coefficients()
        .iter()
        .chain(a.denominator.coefficients())
    {
        let product = k.multiply(&common, c)?;
        let missing = Constant {
            numerator: product.denominator,
            denominator: k.one().denominator,
        };
        common = k.multiply(&common, &missing)?;
        if common.numerator.terms().len() > TERMS {
            return Ok(None);
        }
    }
    let plane = |p: &Polynomial<Constant>| -> Result<Plane, Error> {
        let mut found = Plane::new();
        for (power, c) in p.coefficients().iter().enumerate() {
            let whole = k.multiply(c, &common)?;
            let Some(scale) = k.rational_value(&Constant {
                numerator: whole.denominator.clone(),
                denominator: k.one().denominator,
            }) else {
                return Err(crate::internal("a denominator was not cleared"));
            };
            for (monomial, value) in whole.numerator.terms() {
                let exponent = monomial.exponents().first().copied().unwrap_or(0);
                let value = Rational::from_integer(value.clone()).divide(&scale, k.ctx.run())?;
                found.insert((power as u32, exponent), value);
            }
        }
        Ok(found)
    };
    Ok(Some((plane(&a.numerator)?, plane(&a.denominator)?)))
}

/// The most terms of a common denominator.
const TERMS: usize = 400;

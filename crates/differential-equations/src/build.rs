//! Building and reading expressions through `ctx`.

use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, FactBits, IdSet, Integer, NodeView,
    Rational, StandardDomain, SymbolOptions, Value,
};
use verin_rewriting::Decision;

pub fn integer(ctx: &Ctx<'_>, value: i64) -> Result<Expr, Error> {
    ctx.integer(Integer::from_i64(value))
}

pub fn rational(ctx: &Ctx<'_>, value: &Rational) -> Result<Expr, Error> {
    if value.is_integer() {
        return ctx.integer(value.numerator().clone());
    }
    ctx.rational(value.clone())
}

/// `numerator / denominator` for a nonzero `denominator`.
pub fn ratio(ctx: &Ctx<'_>, numerator: i64, denominator: i64) -> Result<Expr, Error> {
    let value = Rational::new(
        Integer::from_i64(numerator),
        Integer::from_i64(denominator),
        ctx.run(),
    )?;
    rational(ctx, &value)
}

pub fn add(ctx: &Ctx<'_>, terms: &[Expr]) -> Result<Expr, Error> {
    match terms {
        [] => integer(ctx, 0),
        [only] => Ok(*only),
        _ => ctx.construct_builtin(F::Add, terms),
    }
}

pub fn multiply(ctx: &Ctx<'_>, factors: &[Expr]) -> Result<Expr, Error> {
    match factors {
        [] => integer(ctx, 1),
        [only] => Ok(*only),
        _ => ctx.construct_builtin(F::Multiply, factors),
    }
}

pub fn negate(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    multiply(ctx, &[integer(ctx, -1)?, e])
}

pub fn subtract(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    add(ctx, &[a, negate(ctx, b)?])
}

pub fn divide(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    let inverse = ctx.power(b, integer(ctx, -1)?)?;
    multiply(ctx, &[a, inverse])
}

pub fn power(ctx: &Ctx<'_>, base: Expr, exponent: i64) -> Result<Expr, Error> {
    ctx.power(base, integer(ctx, exponent)?)
}

/// `√e`, as `|b|` for the square of a real `b`.
pub fn square_root(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    if let Some(&[base, exponent]) = arguments_of(ctx, e, F::Power)?
        && let Some(half) = half_of_even(ctx, exponent)?
        && is_real(ctx, base)?
    {
        return ctx.power(magnitude(ctx, base)?, half);
    }
    ctx.power(e, ratio(ctx, 1, 2)?)
}

/// `n` for the integer `2 n`.
fn half_of_even(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Expr>, Error> {
    let Some(value) = rational_value(ctx, e)?.filter(Rational::is_integer) else {
        return Ok(None);
    };
    let half = value.multiply(
        &Rational::new(Integer::ONE, Integer::from_i64(2), ctx.run())?,
        ctx.run(),
    )?;
    if !half.is_integer() {
        return Ok(None);
    }
    rational(ctx, &half).map(Some)
}

/// `ⅈ = (-1)^(1/2)`.
pub fn imaginary_unit(ctx: &Ctx<'_>) -> Result<Expr, Error> {
    square_root(ctx, integer(ctx, -1)?)
}

pub fn exponential(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(F::Exp, &[e])
}

pub fn logarithm(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(F::Log, &[e])
}

pub fn magnitude(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(F::Magnitude, &[e])
}

pub fn equal(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(F::Equal, &[a, b])
}

pub fn nonzero(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(F::NotEqual, &[e, integer(ctx, 0)?])
}

/// `e ≥ 0`.
pub fn nonnegative(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(F::GreaterOrEqual, &[e, integer(ctx, 0)?])
}

pub fn truth(ctx: &Ctx<'_>, value: bool) -> Result<Expr, Error> {
    ctx.construct_builtin(if value { F::True } else { F::False }, &[])
}

/// `f(argument)` for a registered function `name`.
pub fn call(ctx: &Ctx<'_>, name: &str, arguments: &[Expr]) -> Result<Expr, Error> {
    let function = ctx
        .registry()
        .function(name)
        .ok_or_else(|| crate::internal(&format!("the function {name} is not registered")))?;
    ctx.construct(function, arguments)
}

pub fn is_call(ctx: &Ctx<'_>, e: Expr, name: &str) -> Result<bool, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call { function, .. } => ctx
            .registry()
            .function_descriptor(function)
            .is_some_and(|descriptor| descriptor.name == name),
        _ => false,
    })
}

/// The arguments of `e` when it is a call of `builtin`.
pub fn arguments_of<'w>(ctx: &Ctx<'w>, e: Expr, builtin: F) -> Result<Option<&'w [Expr]>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == builtin.id() => Some(arguments),
        _ => None,
    })
}

/// The terms of a sum, or `e` alone.
pub fn terms(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<Expr>, Error> {
    Ok(match arguments_of(ctx, e, F::Add)? {
        Some(terms) => terms.to_vec(),
        None => vec![e],
    })
}

/// The factors of a product, or `e` alone.
pub fn factors(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<Expr>, Error> {
    Ok(match arguments_of(ctx, e, F::Multiply)? {
        Some(factors) => factors.to_vec(),
        None => vec![e],
    })
}

pub fn rational_value(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Rational>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(value) => Some(Rational::from_integer(value.clone())),
        NodeView::Rational(value) => Some(value.clone()),
        _ => None,
    })
}

pub fn is_zero(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(matches!(ctx.view(e)?, NodeView::Integer(value) if value.is_zero()))
}

/// Whether the value is real wherever it is defined, by its facts.
pub fn is_real(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(ctx
        .facts(e)?
        .domain
        .standard
        .contains(StandardDomain::REALS))
}

pub fn mentions(ctx: &Ctx<'_>, e: Expr, symbol: Expr) -> Result<bool, Error> {
    ctx.has_free_symbol(e, symbol)
}

/// The value without its guards, which are added to `conditions`.
pub fn unguard(ctx: &Ctx<'_>, e: Expr, conditions: &mut Vec<Expr>) -> Result<Expr, Error> {
    let e = ctx.force(e)?;
    Ok(match ctx.view(e)? {
        NodeView::Guarded {
            value,
            conditions: guards,
        } => {
            for guard in guards {
                add_condition(ctx, conditions, *guard)?;
            }
            value
        }
        _ => e,
    })
}

/// Adds `condition` unless it is known to hold or already there. A
/// conjunction is added part by part.
pub fn add_condition(
    ctx: &Ctx<'_>,
    conditions: &mut Vec<Expr>,
    condition: Expr,
) -> Result<(), Error> {
    if let Some(parts) = arguments_of(ctx, condition, F::And)? {
        for part in parts {
            add_condition(ctx, conditions, *part)?;
        }
        return Ok(());
    }
    // A condition with guards holds where they and its claim hold.
    if let NodeView::Guarded {
        value,
        conditions: guards,
    } = ctx.view(condition)?
    {
        for part in guards.iter().chain([&value]) {
            add_condition(ctx, conditions, *part)?;
        }
        return Ok(());
    }
    // `v = v` is how a rule says that `v` must be defined: it stays.
    let states_definedness = match arguments_of(ctx, condition, F::Equal)? {
        Some(&[a, b]) => a == b && ctx.facts(a)?.bits.contains(FactBits::HAS_PARTIAL),
        _ => false,
    };
    if (states_definedness || !decide(ctx, condition)?.proved()) && !conditions.contains(&condition)
    {
        conditions.push(condition);
    }
    Ok(())
}

/// What the facts of its parts say about `condition`. Only a condition that
/// is [`proved`](Decision::proved) can be dropped: `1/a ≠ 0` is true
/// wherever it has a value, and says `a ≠ 0` besides.
pub fn decide(ctx: &Ctx<'_>, condition: Expr) -> Result<Decision, Error> {
    if arguments_of(ctx, condition, F::True)?.is_some() {
        return Ok(Decision::Everywhere(true));
    }
    if arguments_of(ctx, condition, F::False)?.is_some() {
        return Ok(Decision::Everywhere(false));
    }
    verin_rewriting::decide_condition(ctx, condition)
}

/// A bound on `e` as one on its product form, in which squares show.
pub fn bound_on_factors(ctx: &Ctx<'_>, condition: Expr) -> Result<Expr, Error> {
    for relation in [F::Greater, F::GreaterOrEqual, F::Less, F::LessOrEqual] {
        if let Some(&[a, b]) = arguments_of(ctx, condition, relation)? {
            let gap = rewritten(ctx, "factor", subtract(ctx, a, b)?)?;
            let gap = unguard(ctx, gap, &mut Vec::new())?;
            return ctx.construct_builtin(relation, &[gap, integer(ctx, 0)?]);
        }
    }
    Ok(condition)
}

/// The conjunction of `conditions`.
pub fn conjunction(ctx: &Ctx<'_>, conditions: &[Expr]) -> Result<Expr, Error> {
    match conditions {
        [] => truth(ctx, true),
        [only] => Ok(*only),
        _ => ctx.construct_builtin(F::And, conditions),
    }
}

/// Another area's operation that returns an expression.
///
/// What is too wide for it is refused, as an error that says so.
pub fn operation(ctx: &Ctx<'_>, name: &str, arguments: &[Value]) -> Result<Expr, Error> {
    if name != "derivative"
        && let Some(&Value::Expr(e)) = arguments.first()
        && !crate::width::is_narrow(ctx, e)?
    {
        return Err(Error::new(
            ErrorKind::RewriteNotFound,
            format!("the expression is too large to {name}"),
        ));
    }
    match ctx.call_named(name, arguments)? {
        Value::Expr(e) => ctx.force(e),
        _ => Err(crate::internal(&format!(
            "{name} did not return an expression"
        ))),
    }
}

/// An algebraic operation on `e` in which unevaluated integrals are
/// symbols: nothing is known about one as a function, and the operations
/// refuse it. What `unknown` occurs in stays.
pub fn algebraic(
    ctx: &Ctx<'_>,
    name: &str,
    e: Expr,
    unknown: Option<Expr>,
    others: &[Value],
) -> Result<Expr, Error> {
    let (mut hidden, mut shown) = (Vec::new(), Vec::new());
    let mut seen = IdSet::default();
    let mut stack = vec![e];
    while let Some(part) = stack.pop() {
        if !seen.insert(part) {
            continue;
        }
        ctx.check()?;
        match ctx.view(part)? {
            NodeView::Call { arguments, .. } => {
                let has_unknown = match unknown {
                    Some(unknown) => mentions(ctx, part, unknown)?,
                    None => false,
                };
                if !is_call(ctx, part, "integral")? {
                    stack.extend_from_slice(arguments);
                } else if !has_unknown {
                    let domain = match is_real_where(ctx, part, &[])? {
                        true => Some(call(ctx, "Reals", &[])?),
                        false => None,
                    };
                    let options = SymbolOptions {
                        domain,
                        ..SymbolOptions::default()
                    };
                    let symbol = ctx.fresh_symbol_apart(&[part], 0, options)?;
                    hidden.push((part, symbol));
                    shown.push((symbol, part));
                }
            }
            NodeView::Guarded { value, .. } => stack.push(value),
            _ => {}
        }
    }
    let e = if hidden.is_empty() {
        e
    } else {
        verin_rewriting::substitute_exact(ctx, e, &hidden)?
    };
    let mut arguments = vec![Value::Expr(e)];
    arguments.extend_from_slice(others);
    let found = operation(ctx, name, &arguments)?;
    if shown.is_empty() {
        return Ok(found);
    }
    verin_rewriting::substitute(ctx, found, &shown)
}

/// `∂e/∂variable`, with the conditions under which the rule holds (a point
/// off a branch cut, for example) as guards.
pub fn derivative(ctx: &Ctx<'_>, e: Expr, variable: Expr) -> Result<Expr, Error> {
    operation(
        ctx,
        "derivative",
        &[
            Value::Expr(e),
            Value::Expr(variable),
            Value::Integer(Integer::ONE),
        ],
    )
}

/// `e` in the form `rewrite` (`expand`, `cancel`, `factor`) gives it, or as
/// it is where that does not apply.
pub fn rewritten(ctx: &Ctx<'_>, rewrite: &str, e: Expr) -> Result<Expr, Error> {
    match algebraic(ctx, rewrite, e, None, &[]) {
        Ok(value) => Ok(value),
        Err(error) if crate::is_recoverable(&error) => Ok(e),
        Err(error) => Err(error),
    }
}

/// `e` with the symbols replaced, all at once; `None` where that is
/// undefined everywhere.
pub fn substitute(
    ctx: &Ctx<'_>,
    e: Expr,
    replacements: &[(Expr, Expr)],
) -> Result<Option<Expr>, Error> {
    match verin_rewriting::substitute(ctx, e, replacements) {
        Ok(value) => Ok(Some(value)),
        Err(error) if crate::is_undefined(&error) => Ok(None),
        Err(error) => Err(error),
    }
}

/// `e` with every occurrence of `part` replaced; `None` where that is
/// undefined everywhere.
pub fn replace_part(
    ctx: &Ctx<'_>,
    e: Expr,
    part: Expr,
    value: Expr,
) -> Result<Option<Expr>, Error> {
    match verin_rewriting::substitute_exact(ctx, e, &[(part, value)]) {
        Ok(value) => Ok(Some(value)),
        Err(error) if crate::is_undefined(&error) => Ok(None),
        Err(error) => Err(error),
    }
}

/// The parts of a conjunction, or `condition` alone.
pub fn conjuncts(ctx: &Ctx<'_>, condition: Expr) -> Result<Vec<Expr>, Error> {
    Ok(match arguments_of(ctx, condition, F::And)? {
        Some(parts) => parts.to_vec(),
        None => vec![condition],
    })
}

/// Whether `part` is `e`, or one of the terms and factors `e` is built of.
pub fn mentions_part(ctx: &Ctx<'_>, e: Expr, part: Expr) -> Result<bool, Error> {
    if e == part {
        return Ok(true);
    }
    for builtin in [F::Add, F::Multiply] {
        for &inner in arguments_of(ctx, e, builtin)?.unwrap_or(&[]) {
            if mentions_part(ctx, inner, part)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// Adds what must not vanish for `e` to be defined: the bases of its
/// negative powers and the arguments of its logarithms. The branches of a
/// piecewise value are left out, since each has its own condition.
pub fn divisors(ctx: &Ctx<'_>, e: Expr, found: &mut Vec<Expr>) -> Result<(), Error> {
    let mut seen = IdSet::default();
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        if !seen.insert(e) {
            continue;
        }
        ctx.check()?;
        match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } if function != F::Piecewise.id() => {
                let divisor = match *arguments {
                    [base, exponent] if function == F::Power.id() => rational_value(ctx, exponent)?
                        .is_some_and(|value| value.signum() < 0)
                        .then_some(base),
                    [argument] if function == F::Log.id() => Some(argument),
                    _ => None,
                };
                if let Some(divisor) = divisor
                    && !found.contains(&divisor)
                {
                    found.push(divisor);
                }
                stack.extend_from_slice(arguments);
            }
            NodeView::Guarded { value, .. } => stack.push(value),
            _ => {}
        }
    }
    Ok(())
}

/// The factors that are all nonzero, and defined, exactly where `e` is
/// nonzero and defined.
pub fn split_product(ctx: &Ctx<'_>, e: Expr, parts: &mut Vec<Expr>) -> Result<(), Error> {
    ctx.check()?;
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    {
        if function == F::Multiply.id() {
            for &factor in arguments {
                split_product(ctx, factor, parts)?;
            }
            return Ok(());
        }
        // bʳ for a rational r ≠ 0 is zero, or has no value, only at b = 0.
        if function == F::Magnitude.id()
            || is_call(ctx, e, "sign")?
            || function == F::Power.id() && rational_value(ctx, arguments[1])?.is_some()
        {
            return split_product(ctx, arguments[0], parts);
        }
    }
    if !parts.contains(&e) {
        parts.push(e);
    }
    Ok(())
}

/// Adds the factors of `e` that are not known to be nonzero to `found`.
pub fn add_nonzero(ctx: &Ctx<'_>, found: &mut Vec<Expr>, e: Expr) -> Result<(), Error> {
    let e = unguard(ctx, e, &mut Vec::new())?;
    let mut parts = Vec::new();
    split_product(ctx, e, &mut parts)?;
    for part in parts {
        if !decide(ctx, nonzero(ctx, part)?)?.proved() && !found.contains(&part) {
            found.push(part);
        }
    }
    Ok(())
}

/// The piecewise values in `e`, outside of one another.
pub fn piecewise_parts(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<Expr>, Error> {
    let mut seen = IdSet::default();
    let (mut stack, mut found) = (vec![e], Vec::new());
    while let Some(e) = stack.pop() {
        if !seen.insert(e) {
            continue;
        }
        ctx.check()?;
        match ctx.view(e)? {
            NodeView::Call { function, .. } if function == F::Piecewise.id() => found.push(e),
            // The variable of an integral is bound in it.
            NodeView::Call { arguments, .. } if !is_call(ctx, e, "integral")? => {
                stack.extend_from_slice(arguments);
            }
            NodeView::Guarded { value, .. } => stack.push(value),
            _ => {}
        }
    }
    Ok(found)
}

/// A condition that holds exactly where `condition` has a truth value and
/// does not hold.
pub fn negation(ctx: &Ctx<'_>, condition: Expr) -> Result<Expr, Error> {
    for (relation, opposite, needs_order) in [
        (F::Equal, F::NotEqual, false),
        (F::NotEqual, F::Equal, false),
        (F::Greater, F::LessOrEqual, true),
        (F::GreaterOrEqual, F::Less, true),
        (F::Less, F::GreaterOrEqual, true),
        (F::LessOrEqual, F::Greater, true),
    ] {
        if let Some(&[a, b]) = arguments_of(ctx, condition, relation)?
            && (!needs_order || is_real(ctx, a)? && is_real(ctx, b)?)
        {
            return ctx.construct_builtin(opposite, &[a, b]);
        }
    }
    for (connective, opposite) in [(F::And, F::Or), (F::Or, F::And)] {
        if let Some(parts) = arguments_of(ctx, condition, connective)? {
            let parts = parts
                .iter()
                .map(|part| negation(ctx, *part))
                .collect::<Result<Vec<_>, _>>()?;
            return ctx.construct_builtin(opposite, &parts);
        }
    }
    ctx.construct_builtin(F::Not, &[condition])
}

/// `e` without a positive rational factor.
fn without_scale(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    let mut kept = Vec::new();
    for factor in factors(ctx, e)? {
        match rational_value(ctx, factor)? {
            Some(value) if value.signum() > 0 => {}
            Some(value) if value.signum() < 0 => kept.push(integer(ctx, -1)?),
            _ => kept.push(factor),
        }
    }
    multiply(ctx, &kept)
}

/// Whether a condition among `assumed` says `e > 0`, or `e ≥ 0` unless
/// `strict`.
fn is_assumed_positive(
    ctx: &Ctx<'_>,
    e: Expr,
    assumed: &[Expr],
    strict: bool,
) -> Result<bool, Error> {
    let wanted = without_scale(ctx, e)?;
    for &condition in assumed {
        for (relation, is_above, is_strict) in [
            (F::Greater, true, true),
            (F::Less, false, true),
            (F::GreaterOrEqual, true, false),
            (F::LessOrEqual, false, false),
        ] {
            if strict && !is_strict {
                continue;
            }
            if let Some(&[a, b]) = arguments_of(ctx, condition, relation)? {
                let gap = if is_above {
                    subtract(ctx, a, b)?
                } else {
                    subtract(ctx, b, a)?
                };
                if without_scale(ctx, gap)? == wanted {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

/// Whether `e` is real wherever it has a value and the `assumed` conditions
/// hold, as far as its form shows it. Of an unevaluated integral a real
/// antiderivative is meant.
///
/// For a formula made from antiderivatives this says that real constants
/// give every real solution: `log(x)` in place of `log|x|` gives none for
/// `x < 0`, and `√x` is as bad.
pub fn is_real_where(ctx: &Ctx<'_>, e: Expr, assumed: &[Expr]) -> Result<bool, Error> {
    ctx.check()?;
    if is_real(ctx, e)? {
        return Ok(true);
    }
    let parts = match ctx.view(e)? {
        NodeView::Guarded { value, .. } => return is_real_where(ctx, value, assumed),
        NodeView::Call {
            function,
            arguments,
        } => {
            let is = |builtin: F| function == builtin.id();
            if is(F::Multiply) {
                // ⅈ √(4 x) is real for x ≤ 0.
                let mut turns = 0;
                for &factor in arguments {
                    if is_imaginary_where(ctx, factor, assumed)? {
                        turns += 1;
                    } else if !is_real_where(ctx, factor, assumed)? {
                        return Ok(false);
                    }
                }
                return Ok(turns % 2 == 0);
            }
            if is(F::Power) {
                match rational_value(ctx, arguments[1])? {
                    Some(n) if n.is_integer() => &arguments[..1],
                    _ if is_assumed_positive(ctx, arguments[0], assumed, false)?
                        || is_nonnegative(ctx, arguments[0])? =>
                    {
                        arguments
                    }
                    _ => return Ok(false),
                }
            } else if is(F::Log) {
                if !is_assumed_positive(ctx, arguments[0], assumed, true)?
                    && !is_nonnegative(ctx, arguments[0])?
                {
                    return Ok(false);
                }
                arguments
            } else if [F::Add, F::Exp, F::Sin, F::Cos, F::Tan]
                .iter()
                .any(|builtin| is(*builtin))
                || ["sinh", "cosh", "tanh", "arctan", "conjugate"]
                    .iter()
                    .any(|name| is_call(ctx, e, name).unwrap_or(false))
            {
                arguments
            } else if is_call(ctx, e, "integral")? {
                &arguments[..1]
            } else if is(F::Piecewise) {
                let mut assumed = assumed.to_vec();
                for &[value, condition] in arguments.as_chunks::<2>().0 {
                    let mut own = assumed.clone();
                    add_condition(ctx, &mut own, condition)?;
                    if !is_real_where(ctx, value, &own)? {
                        return Ok(false);
                    }
                    let other = negation(ctx, condition)?;
                    add_condition(ctx, &mut assumed, other)?;
                }
                return Ok(true);
            } else {
                return Ok(false);
            }
        }
        _ => return Ok(false),
    };
    for &part in parts {
        if !is_real_where(ctx, part, assumed)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether `e` is `ⅈ`, or an odd power of `√b` with `b ≤ 0`.
fn is_imaginary_where(ctx: &Ctx<'_>, e: Expr, assumed: &[Expr]) -> Result<bool, Error> {
    let Some(&[base, exponent]) = arguments_of(ctx, e, F::Power)? else {
        return Ok(false);
    };
    let is_root = rational_value(ctx, exponent)?
        .is_some_and(|value| *value.denominator() == Integer::from_i64(2));
    if !is_root {
        return Ok(false);
    }
    let opposite = negate(ctx, base)?;
    Ok(is_assumed_positive(ctx, opposite, assumed, false)? || is_nonnegative(ctx, opposite)?)
}

/// Whether the facts say `e ≥ 0` wherever `e` has a value.
fn is_nonnegative(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    if !is_real(ctx, e)? {
        return Ok(false);
    }
    let bound = nonnegative(ctx, e)?;
    let holds = decide(ctx, bound)?.where_defined("only values of the expression are asked about");
    Ok(holds == verin_kernel::Truth::True)
}

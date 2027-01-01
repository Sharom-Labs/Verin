//! Discrete folds: make a scoped value, then use only methods whose
//! domain, order and definedness requirements have been established.

use verin_rewriting::binder;
mod domain;
mod geometric;
mod hypergeometric;
#[doc(hidden)]
pub use hypergeometric::replay as replay_sum_certificate;
mod numerical;
mod operation;

#[doc(hidden)]
pub use numerical::{InversePower, NumericSum, numeric_sum, pending_sum};
mod polynomial;
mod polynomial_geometric;
mod powers;
mod rational_folds;
mod rational_interval;

use verin_kernel::{
    BuiltinFunction as B, Construction, Ctx, Decorations, Error, ErrorKind, Expr, FactBits,
    FunctionDescriptor, FunctionProperties, Integer, NodeView, PropertyValue, RegistrationError,
    RegistryBuilder, RuleOutcome, Truth, Value,
};

use domain::Domain;
use operation::{Found, operation};
use verin_kernel::StandardDomain;

const SUM: &str = "sum";
const PRODUCT: &str = "product";

// These heads are supplied by calculus. Folds need only their registry names,
// not a dependency on the limit algorithm or its registration.
const NO_LIMIT: &str = "no_limit";
const OSCILLATION_BOUNDS: &str = "oscillation_bounds";

/// Register the discrete fold operations and their scoped expression heads.
pub fn register(
    builder: &mut RegistryBuilder,
    sum: verin_kernel::Implementation,
) -> Result<(), RegistrationError> {
    binder::register_names(builder)?;
    numerical::register(builder)?;
    let incomplete = builder.property_key(verin_rewriting::UNEVALUATED_OPERATION);
    for name in [SUM, PRODUCT] {
        let head = builder.function(FunctionDescriptor {
            name: name.into(),
            decorations: Decorations::default(),
            arity: None,
            properties: FunctionProperties {
                keeps_argument_guards: true,
                ..Default::default()
            },
            construct: Some(validate_node),
            facts: None,
        })?;
        builder.function_property(head, incomplete, PropertyValue::Flag(true))?;
    }
    builder.operation_with_pending_facts(SUM, sum, numerical::facts)?;
    builder.operation_with_pending_facts(
        PRODUCT,
        |ctx, args| operation(ctx, args, true, None),
        numerical::validate,
    )
}

fn validate_node(call: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = call.ctx();
    match call.arguments() {
        [lambda, _] | [lambda, _, _]
            if matches!(ctx.view(*lambda)?, NodeView::Lambda { arity: 1.., .. }) =>
        {
            Ok(RuleOutcome::Keep)
        }
        [source, indices, over] => {
            let input = input(
                ctx,
                &[
                    Value::Expr(*source),
                    Value::Expr(*indices),
                    Value::Expr(*over),
                ],
            )?;
            let body = binder::abstract_body(ctx, input.source, &input.variables)?;
            let name = &ctx
                .registry()
                .function_descriptor(call.function())
                .expect("registered fold")
                .name;
            let value = scoped(ctx, body, input.over, &input.domains, name)?;
            Ok(RuleOutcome::Replace(binder::with_names(
                ctx,
                value,
                &input.variables,
            )?))
        }
        _ => Err(crate::invalid(
            "expression",
            "a stored fold takes a body, indices and a domain",
        )),
    }
}

fn expression(ctx: &Ctx<'_>, input: &Value, parameter: &str) -> Result<Expr, Error> {
    match input {
        Value::Expr(e) => Ok(*e),
        Value::Integer(n) => ctx.integer(n.clone()),
        Value::List(items) => {
            let items = items
                .iter()
                .map(|item| expression(ctx, item, parameter))
                .collect::<Result<Vec<_>, _>>()?;
            ctx.construct_builtin(B::Tuple, &items)
        }
        _ => Err(crate::invalid(
            parameter,
            "use an expression or a tuple of expressions",
        )),
    }
}

struct Input {
    source: Expr,
    variables: Vec<Expr>,
    over: Expr,
    domains: Vec<Option<Expr>>,
}

fn input(ctx: &Ctx<'_>, args: &[Value]) -> Result<Input, Error> {
    let [Value::Expr(source), variables, over] = args else {
        return Err(crate::invalid(
            "expression",
            "give an expression, its bound variables and a set or range",
        ));
    };
    let variable = expression(ctx, variables, "variables")?;
    let variables = tuple(ctx, variable)?.map_or_else(|| vec![variable], |v| v.to_vec());
    let over = expression(ctx, over, "over")?;
    if variables.is_empty() {
        return Err(crate::invalid(
            "variables",
            "give at least one bound symbol",
        ));
    }
    let mut domains = Vec::with_capacity(variables.len());
    for (i, &variable) in variables.iter().enumerate() {
        let NodeView::Symbol(id) = ctx.view(variable)? else {
            return Err(crate::invalid("variables", "indices must be symbols"));
        };
        if variables[..i].contains(&variable) {
            return Err(crate::invalid("variables", "give each index exactly once"));
        }
        domains.push(ctx.symbol_definition(id)?.domain);
    }

    Ok(Input {
        source: *source,
        variables,
        over,
        domains,
    })
}

/// Tie a recorded telescoping identity to the scoped sum that produced it.
#[doc(hidden)]
pub fn sum_certificate_matches(
    ctx: &Ctx<'_>,
    args: &[Value],
    body: Expr,
    lower: Expr,
    upper: Expr,
) -> Result<bool, Error> {
    let Input {
        source,
        variables,
        over,
        domains,
    } = input(ctx, args)?;
    if variables.len() != 1 {
        return Ok(false);
    }
    let domain = Domain::read(ctx, over, 1)?;
    let bounds_match = match domain {
        Domain::Range(a, b) => a == lower && b == upper,
        Domain::Right(a) => a == lower && upper == ctx.construct_builtin(B::Infinity, &[])?,
        _ => false,
    };
    Ok(bounds_match
        && admissible(ctx, declared_domain(&domains), domain)?
        && binder::abstract_body(ctx, source, &variables)? == body)
}

/// Result of recognizing a complete power-series term formula.
#[doc(hidden)]
pub enum SeriesTail {
    Value(Expr),
    RealOscillation,
}

type SeriesSum = fn(&Ctx<'_>, Expr, Expr) -> Result<Option<SeriesTail>, Error>;

#[doc(hidden)]
pub fn sum_operation(ctx: &Ctx<'_>, args: &[Value], series: SeriesSum) -> Result<Value, Error> {
    operation(ctx, args, false, Some(series))
}

fn evaluate(
    ctx: &Ctx<'_>,
    args: &[Value],
    product: bool,
    series: Option<SeriesSum>,
) -> Result<Found, Error> {
    let Input {
        source,
        variables,
        over,
        domains,
    } = input(ctx, args)?;
    let domain = Domain::read(ctx, over, variables.len())?;
    let body = binder::abstract_body(ctx, source, &variables)?;
    if !product
        && variables.len() == 1
        && hypergeometric::candidate(ctx, body, domain)?
        && admissible(ctx, declared_domain(&domains), domain)?
        && let Some(value) = hypergeometric::sum(ctx, body, domain, args)?
    {
        return Ok(Found::Closed(value));
    }
    if !product
        && !ctx.recording()
        && matches!(domains.as_slice(), [None])
        && let Domain::Range(start, end) = domain
        && let Some(value) = rational_interval::sum(ctx, body, start, end)?
    {
        return Ok(Found::Closed(value));
    }
    if let Some(value) = finite(ctx, body, &domains, domain, product)? {
        return Ok(Found::Terms(value));
    }
    let problem = scoped(
        ctx,
        body,
        over,
        &domains,
        if product { PRODUCT } else { SUM },
    )?;
    if variables.len() == 1
        && admissible(ctx, declared_domain(&domains), domain)?
        && let Some(value) = closed_form(ctx, body, domain, product, problem)?
    {
        let value = if matches!(ctx.view(value)?, NodeView::Call { function, .. } if ctx.registry().function(crate::NO_LIMIT) == Some(function))
        {
            binder::with_names(ctx, value, &variables)?
        } else {
            value
        };
        return Ok(Found::Closed(value));
    }
    if let (Some(series), Domain::Right(start)) = (series, domain)
        && variables.len() == 1
        && admissible(ctx, declared_domain(&domains), domain)?
        && let Some(answer) = series(ctx, body, start)?
    {
        let value = match answer {
            SeriesTail::Value(value) => value,
            SeriesTail::RealOscillation => {
                let lo = ctx.construct_builtin(B::NegativeInfinity, &[])?;
                let hi = ctx.construct_builtin(B::Infinity, &[])?;
                binder::with_names(
                    ctx,
                    geometric::oscillation(ctx, problem, lo, hi)?,
                    &variables,
                )?
            }
        };
        return Ok(Found::Closed(value));
    }
    Ok(Found::Closed(binder::with_names(ctx, problem, &variables)?))
}

fn scoped_sum_from_args(ctx: &Ctx<'_>, args: &[Value], body: Expr) -> Result<Expr, Error> {
    let input = input(ctx, args)?;
    binder::with_names(
        ctx,
        scoped(ctx, body, input.over, &input.domains, SUM)?,
        &input.variables,
    )
}

fn scoped(
    ctx: &Ctx<'_>,
    body: Expr,
    over: Expr,
    domains: &[Option<Expr>],
    name: &str,
) -> Result<Expr, Error> {
    let head = ctx
        .registry()
        .function(name)
        .expect("registered with its operation");
    let mut arguments = vec![body, over];
    // A prior simplification of a typed variable may depend on its domain.
    // Retain the declarations if this operation cannot evaluate now.
    if domains.iter().any(Option::is_some) {
        let untyped = ctx.construct_builtin(B::Tuple, &[])?;
        let domains = domains
            .iter()
            .map(|d| d.unwrap_or(untyped))
            .collect::<Vec<_>>();
        arguments.push(ctx.construct_builtin(B::Tuple, &domains)?);
    }
    ctx.construct(head, &arguments)
}

fn declared_domain(domains: &[Option<Expr>]) -> Option<Expr> {
    domains[0]
}

// Bound domains may already have simplified the source. Use a closed form
// only when the entire iteration range lies within that declared set.
fn admissible(ctx: &Ctx<'_>, declared: Option<Expr>, domain: Domain<'_>) -> Result<bool, Error> {
    let Some(declared) = declared else {
        return Ok(true);
    };
    let NodeView::Call {
        function,
        arguments: [],
    } = ctx.view(declared)?
    else {
        return Ok(false);
    };
    let name = &ctx
        .registry()
        .function_descriptor(function)
        .expect("registered domain")
        .name;
    Ok(match name.as_str() {
        "Integers" | "Rationals" | "Reals" | "Complexes" | "ExtendedReals"
        | "ExtendedComplexes" => true,
        "Naturals" | "NonnegativeReals" | "PositiveReals" => match domain {
            Domain::Range(a, _) | Domain::Right(a) => {
                let test = if name == "PositiveReals" {
                    B::Greater
                } else {
                    B::GreaterOrEqual
                };
                truth(ctx, ctx.construct_builtin(test, &[a, int(ctx, 0)?])?)? == Truth::True
            }
            _ => false,
        },
        _ => false,
    })
}

fn closed_form(
    ctx: &Ctx<'_>,
    body: Expr,
    domain: Domain<'_>,
    product: bool,
    problem: Expr,
) -> Result<Option<Expr>, Error> {
    match domain {
        Domain::Range(a, b) => {
            let empty = ctx.construct_builtin(B::Less, &[b, a])?;
            let empty_truth = truth(ctx, empty)?;
            let value = if empty_truth == Truth::True {
                Some(int(ctx, i64::from(product))?)
            } else if let Some(value) = geometric::finite(ctx, body, a, b, product)? {
                Some(value)
            } else if product {
                rational_folds::product(ctx, body, a, b)?
            } else if let Some(value) = polynomial::sum(ctx, body, a, b)? {
                Some(value)
            } else {
                rational_folds::sum(ctx, body, a, b)?
            };
            let Some(mut value) = value else {
                return Ok(None);
            };
            value = normalize(ctx, value)?;
            if empty_truth == Truth::Unknown {
                let yes = ctx.construct_builtin(B::True, &[])?;
                value = ctx.construct_builtin(
                    B::Piecewise,
                    &[int(ctx, i64::from(product))?, empty, value, yes],
                )?;
            }
            let integers = ctx.registry().function("Integers").expect("standard set");
            let integers = ctx.construct(integers, &[])?;
            let mut guards = Vec::new();
            for bound in [a, b] {
                if !ctx
                    .facts(bound)?
                    .domain
                    .standard
                    .contains(StandardDomain::INTEGERS)
                {
                    guards.push(ctx.construct_builtin(B::Element, &[bound, integers])?);
                }
            }
            ctx.guarded(value, &guards).map(Some)
        }
        Domain::Right(start)
            if !product && let Some(value) = rational_folds::infinite_sum(ctx, body, start)? =>
        {
            Ok(Some(value))
        }
        Domain::Right(start)
            if !product && let Some(infinity) = powers::harmonic(ctx, body, start)? =>
        {
            Ok(Some(infinity))
        }
        Domain::Right(start)
            if product
                && let Some(value) =
                    rational_folds::infinite_product(ctx, body, start, problem)? =>
        {
            Ok(Some(value))
        }
        Domain::Right(start)
            if !product
                && let Some(value) = polynomial_geometric::sum(ctx, body, start, problem)? =>
        {
            Ok(Some(value))
        }
        Domain::Right(start) | Domain::Left(start) => geometric::infinite(
            ctx,
            body,
            start,
            matches!(domain, Domain::Left(_)),
            product,
            problem,
        ),
        Domain::Both => geometric::two_sided(ctx, body, product, problem),
        _ => Ok(None),
    }
}

// Restrict the general factorizer to small univariate rational expressions.
// In particular, never submit factorials, symbolic exponents, or case splits.
fn normalize(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    fn weight(
        ctx: &Ctx<'_>,
        e: Expr,
        symbol: &mut Option<Expr>,
        fuel: &mut u32,
    ) -> Result<Option<u32>, Error> {
        if *fuel == 0 {
            return Ok(None);
        }
        *fuel -= 1;
        let size = match ctx.view(e)? {
            NodeView::Integer(n) if n.bit_length() <= 64 => 0,
            NodeView::Rational(q)
                if q.numerator().bit_length().max(q.denominator().bit_length()) <= 64 =>
            {
                0
            }
            NodeView::Symbol(_)
                if ctx.facts(e)?.is_finite_scalar() && symbol.is_none_or(|s| s == e) =>
            {
                *symbol = Some(e);
                1
            }
            NodeView::Call {
                function,
                arguments,
            } if function == B::Add.id() || function == B::Multiply.id() => {
                let mut sum = 0;
                for &part in arguments {
                    let Some(w) = weight(ctx, part, symbol, fuel)? else {
                        return Ok(None);
                    };
                    sum += w;
                    if sum > 12 {
                        return Ok(None);
                    }
                }
                sum
            }
            NodeView::Call {
                function,
                arguments: [base, exponent],
            } if function == B::Power.id() => {
                let NodeView::Integer(n) = ctx.view(*exponent)? else {
                    return Ok(None);
                };
                let Some(p) = n.to_i64().map(i64::unsigned_abs).filter(|&p| p <= 8) else {
                    return Ok(None);
                };
                let Some(w) = weight(ctx, *base, symbol, fuel)? else {
                    return Ok(None);
                };
                w * p as u32
            }
            _ => return Ok(None),
        };
        Ok((size <= 12).then_some(size))
    }
    if let Some(op) = ctx.operation("factor")
        && weight(ctx, e, &mut None, &mut 48)?.is_some_and(|d| d != 0)
        && let Value::Expr(value) = ctx.call(op, &[Value::Expr(e)])?
    {
        return Ok(value);
    }
    Ok(e)
}

fn int(ctx: &Ctx<'_>, n: i64) -> Result<Expr, Error> {
    ctx.integer(Integer::from_i64(n))
}
fn neg(ctx: &Ctx<'_>, a: Expr) -> Result<Expr, Error> {
    ctx.multiply(int(ctx, -1)?, a)
}
fn sub(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    ctx.add(a, neg(ctx, b)?)
}
fn div(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    ctx.multiply(a, ctx.power(b, int(ctx, -1)?)?)
}
fn rational(ctx: &Ctx<'_>, e: Expr) -> Result<Option<verin_kernel::Rational>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(n) => Some(verin_kernel::Rational::from_integer(n.clone())),
        NodeView::Rational(q) => Some(q.clone()),
        _ => None,
    })
}

fn tuple<'w>(ctx: &Ctx<'w>, e: Expr) -> Result<Option<&'w [Expr]>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Tuple.id() => Some(arguments),
        _ => None,
    })
}

/// The truth of `condition` at every point; `Unknown` also where it is
/// decided but may have no value, because the callers drop a settled
/// condition.
fn truth(ctx: &Ctx<'_>, condition: Expr) -> Result<Truth, Error> {
    Ok(match ctx.view(condition)? {
        NodeView::Call { function, .. } if function == B::True.id() => Truth::True,
        NodeView::Call { function, .. } if function == B::False.id() => Truth::False,
        // `always == False` is only one counterexample, not a proof that
        // the condition is uniformly false. Decide its negation instead.
        NodeView::Call { .. }
            if ctx.operation("always").is_some()
                && verin_rewriting::condition_is_total(ctx, condition)? =>
        {
            let always = |e| ctx.call_named("always", &[Value::Expr(e)]);
            if always(condition)? == Value::Truth(Truth::True) {
                Truth::True
            } else if always(ctx.construct_builtin(B::Not, &[condition])?)?
                == Value::Truth(Truth::True)
            {
                Truth::False
            } else {
                Truth::Unknown
            }
        }
        _ => Truth::Unknown,
    })
}

const MAX_TERMS: u64 = 4096;

fn finite(
    ctx: &Ctx<'_>,
    body: Expr,
    declared: &[Option<Expr>],
    domain: Domain<'_>,
    product: bool,
) -> Result<Option<Expr>, Error> {
    let ordered = matches!(domain, Domain::Range(_, _) | Domain::Point(_))
        || matches!(domain, Domain::Finite(points) if points.len() <= 1)
        || matches!(domain, Domain::Finite(points) if declared.len() == 1 && points.iter().all(|&point| matches!(ctx.view(point), Ok(NodeView::Integer(_)))));
    let mut accumulator = None;
    let mut non_scalar = Vec::new();
    let mut push = |point: &[Expr]| -> Result<bool, Error> {
        let term = specialize(ctx, body, declared, point)?;
        if product && !ordered && !ctx.facts(term)?.bits.contains(FactBits::SCALAR) {
            for &earlier in &non_scalar {
                if term == earlier {
                    continue;
                }
                if ctx.facts(term)?.domain.shape.is_none()
                    || ctx.facts(earlier)?.domain.shape.is_none()
                {
                    return Ok(false);
                }
                let forward = combine(ctx, earlier, term, true)?;
                let backward = combine(ctx, term, earlier, true)?;
                if forward != backward {
                    if domain::distinct(ctx, forward, backward)? {
                        return Err(crate::invalid(
                            "over",
                            "use an ordered integer range for noncommuting factors",
                        ));
                    }
                    return Ok(false);
                }
            }
            non_scalar.push(term);
        }
        accumulator = Some(match accumulator {
            None => term,
            Some(previous) => combine(ctx, previous, term, product)?,
        });
        Ok(true)
    };
    if !visit_finite(ctx, declared.len(), domain, &mut push)? {
        return Ok(None);
    }
    accumulator.map_or_else(
        || {
            ctx.integer(if product { Integer::ONE } else { Integer::ZERO })
                .map(Some)
        },
        |e| Ok(Some(e)),
    )
}

fn specialize(
    ctx: &Ctx<'_>,
    body: Expr,
    declared: &[Option<Expr>],
    point: &[Expr],
) -> Result<Expr, Error> {
    ctx.check()?;
    if point.len() != declared.len() {
        return Err(crate::invalid(
            "over",
            "each point must have one value per index",
        ));
    }
    let mut guards = Vec::new();
    for (&value, &domain) in point.iter().zip(declared) {
        if let Some(domain) = domain {
            let condition = ctx.construct_builtin(B::Element, &[value, domain])?;
            match truth(ctx, condition)? {
                Truth::True => {}
                Truth::False => {
                    return Err(crate::invalid(
                        "over",
                        "an index value is outside the symbol's declared domain",
                    ));
                }
                _ => guards.push(condition),
            }
        }
    }
    ctx.guarded(binder::instantiate(ctx, body, point)?, &guards)
}

fn visit_finite(
    ctx: &Ctx<'_>,
    arity: usize,
    domain: Domain<'_>,
    push: &mut impl FnMut(&[Expr]) -> Result<bool, Error>,
) -> Result<bool, Error> {
    match domain {
        Domain::Range(start, end) => {
            let (NodeView::Integer(start), NodeView::Integer(end)) =
                (ctx.view(start)?, ctx.view(end)?)
            else {
                return Ok(false);
            };
            let count = if end < start {
                0
            } else {
                match end
                    .subtract(start)
                    .to_i128()
                    .and_then(|d| u64::try_from(d).ok())
                {
                    Some(d) if d < MAX_TERMS => d + 1,
                    _ => return Ok(false),
                }
            };
            let mut index = start.clone();
            for _ in 0..count {
                if !push(&[ctx.integer(index.clone())?])? {
                    return Ok(false);
                }
                index = index.add(&Integer::ONE);
            }
        }
        Domain::Finite(points) => {
            if points.len() > MAX_TERMS as usize {
                return Ok(false);
            }
            let mut sorted = Vec::new();
            if arity == 1
                && points.len() > 1
                && points
                    .iter()
                    .all(|&p| matches!(ctx.view(p), Ok(NodeView::Integer(_))))
            {
                for &point in points {
                    let NodeView::Integer(n) = ctx.view(point)? else {
                        unreachable!("checked above")
                    };
                    sorted.push((n, point));
                }
                sorted.sort_unstable_by_key(|(n, _)| *n);
                for (_, point) in sorted {
                    if !push(&[point])? {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
            // Interning equality is not mathematical inequality. With no
            // proof of distinctness, don't count a possible duplicate twice.
            for (i, &point) in points.iter().enumerate() {
                ctx.check()?;
                for &earlier in &points[..i] {
                    if !domain::distinct(ctx, earlier, point)? {
                        return Ok(false);
                    }
                }
            }
            for &point in points {
                if arity == 1 {
                    if !push(&[point])? {
                        return Ok(false);
                    }
                } else {
                    let parts = tuple(ctx, point)?.ok_or_else(|| {
                        crate::invalid("over", "use a set of tuples for several indices")
                    })?;
                    if !push(parts)? {
                        return Ok(false);
                    }
                }
            }
        }
        Domain::Empty => {}
        Domain::Point(p) => {
            if !push(&[p])? {
                return Ok(false);
            }
        }
        _ => return Ok(false),
    }
    Ok(true)
}

fn combine(ctx: &Ctx<'_>, a: Expr, b: Expr, product: bool) -> Result<Expr, Error> {
    let matrix = ctx.facts(a)?.domain.shape.is_some() || ctx.facts(b)?.domain.shape.is_some();
    if matrix {
        let name = if product {
            "matrix_multiply"
        } else {
            "matrix_add"
        };
        if let Value::Expr(result) = ctx.call_named(name, &[Value::Expr(a), Value::Expr(b)])? {
            return Ok(result);
        }
        return Err(crate::invalid(
            "expression",
            "the matrix operation did not produce a value",
        ));
    }
    if product {
        ctx.multiply(a, b)
    } else {
        ctx.add(a, b)
    }
}

fn invalid(parameter: &str, message: impl Into<String>) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: parameter.into(),
        },
        message,
    )
}

//! Oriented real interval integrals and scoped, as yet unsolved regions.

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, Expr, FactSlotDescriptor, FactValue, Facts, NodeView,
    RegistrationError, RegistryBuilder, Value,
};

mod continuity;
mod contour;
mod path;
mod symbolic;
pub use contour::{numeric_log::NumericLogRay, numeric_wave::NumericWavePanel};

use verin_rewriting::binder;

const SLOTS: [&str; 3] = [
    "integrate.numeric_body",
    "integrate.numeric_variable",
    "integrate.numeric_over",
];

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    for name in SLOTS {
        builder.fact_slot(FactSlotDescriptor {
            name: name.into(),
            hook: |_, _| Ok(None),
        })?;
    }
    builder.function(verin_kernel::FunctionDescriptor {
        name: "improper_endpoint".into(),
        decorations: Default::default(),
        arity: Some(3),
        properties: Default::default(),
        construct: None,
        facts: None,
    })?;
    builder.operation(crate::ENDPOINT_DERIVATIVE, endpoint_derivative)?;
    Ok(())
}

fn region(ctx: &Ctx<'_>, over: &Value) -> Result<Expr, Error> {
    match over {
        Value::Expr(e) => Ok(*e),
        Value::List(pair) => {
            let [a, b] = pair.as_slice() else {
                return Err(crate::invalid(
                    "over",
                    "give a pair of endpoints or a region",
                ));
            };
            let expr = |v: &Value| match v {
                Value::Expr(e) => Ok(*e),
                Value::Integer(n) => ctx.integer(n.clone()),
                _ => Err(crate::invalid(
                    "over",
                    "interval endpoints must be expressions",
                )),
            };
            ctx.construct_builtin(B::Tuple, &[expr(a)?, expr(b)?])
        }
        _ => Err(crate::invalid(
            "over",
            "give a pair of endpoints or a region",
        )),
    }
}

pub(super) fn bound_argument(ctx: &Ctx<'_>, value: &Value) -> Result<Expr, Error> {
    match value {
        Value::Expr(e) => Ok(*e),
        Value::List(items) => {
            let axes = items
                .iter()
                .map(|item| match item {
                    Value::Expr(e) => Ok(*e),
                    _ => Err(crate::invalid(
                        "variable",
                        "give one or more distinct bound symbols",
                    )),
                })
                .collect::<Result<Vec<_>, _>>()?;
            ctx.construct_builtin(B::Tuple, &axes)
        }
        _ => Err(crate::invalid(
            "variable",
            "give one or more distinct bound symbols",
        )),
    }
}

fn variables(ctx: &Ctx<'_>, variable: Expr) -> Result<Vec<(Expr, Option<Expr>)>, Error> {
    let variables = match ctx.view(variable)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Tuple.id() => arguments,
        _ => std::slice::from_ref(&variable),
    };
    let invalid = || crate::invalid("variable", "give one or more distinct bound symbols");
    if variables.is_empty() {
        return Err(invalid());
    }
    variables
        .iter()
        .enumerate()
        .map(|(i, &e)| {
            let NodeView::Symbol(id) = ctx.view(e)? else {
                return Err(invalid());
            };
            if variables[..i].contains(&e) {
                return Err(invalid());
            }
            Ok((e, ctx.symbol_definition(id)?.domain))
        })
        .collect()
}

pub(super) fn pending_facts(
    ctx: &Ctx<'_>,
    body: Expr,
    variable: Expr,
    method: &str,
    over: &Value,
) -> Result<Facts, Error> {
    variables(ctx, variable)?;
    let over = region(ctx, over)?;
    let mut facts = Facts::default();
    for (name, e) in SLOTS.into_iter().zip([body, variable, over]) {
        facts.slots.push((
            ctx.fact_slot(name)
                .expect("registered definite integral metadata"),
            FactValue(e.to_bits()),
        ));
    }
    let method = verin_incomplete::text(ctx, method)?;
    verin_incomplete::save_pending_inputs(ctx, &mut facts, &[body, variable, method, over])?;
    Ok(facts)
}

pub(super) fn scoped(
    ctx: &Ctx<'_>,
    body: Expr,
    variables: &[(Expr, Option<Expr>)],
    over: Expr,
) -> Result<Expr, Error> {
    let symbols = variables.iter().map(|&(e, _)| e).collect::<Vec<_>>();
    let lambda = binder::abstract_body(ctx, body, &symbols)?;
    let mut args = vec![lambda, over];
    if variables.iter().any(|(_, domain)| domain.is_some()) {
        let untyped = ctx.construct_builtin(B::Tuple, &[])?;
        let domains = variables
            .iter()
            .map(|(_, domain)| domain.unwrap_or(untyped))
            .collect::<Vec<_>>();
        args.push(ctx.construct_builtin(B::Tuple, &domains)?);
    }
    ctx.construct(
        ctx.registry()
            .function(crate::INTEGRAL)
            .expect("registered integral"),
        &args,
    )
}

pub(super) fn integrate(
    ctx: &Ctx<'_>,
    body: Expr,
    variable: Expr,
    method: &str,
    over: &Value,
) -> Result<Expr, Error> {
    let bound = variables(ctx, variable)?;
    let over = region(ctx, over)?;
    let body = ctx.force_tree(body)?;
    let over = ctx.force_tree(over)?;
    if let Some(pullback) = curve_pullback(ctx, body, variable, over)? {
        if !curve_path_covered(ctx, &pullback)? {
            return named_node(ctx, body, variable, over);
        }
        let over = ctx.construct_builtin(B::Tuple, &pullback.endpoints)?;
        return integrate(
            ctx,
            pullback.integrand,
            pullback.parameter,
            method,
            &Value::Expr(over),
        );
    }
    let problem = scoped(ctx, body, &bound, over)?;
    let names = bound.iter().map(|&(name, _)| name).collect::<Vec<_>>();
    if let [(variable, domain)] = bound.as_slice()
        && let Some(path) = path::Path::read(ctx, over)?
    {
        let auto = method == "auto";
        let contour_first = auto && contour::prefers_contour(ctx, body, path)?;
        let mut value = if contour_first {
            contour::integrate(ctx, body, *variable, *domain, path, problem)?
        } else {
            None
        };
        if value.is_none() {
            value = symbolic::integrate(ctx, body, *variable, *domain, path, problem, method)?;
        }
        if value.is_none() && auto && !contour_first {
            value = contour::integrate(ctx, body, *variable, *domain, path, problem)?;
        }
        if let Some(value) = value {
            return if matches!(ctx.view(value)?, NodeView::Call { function, .. } if ctx.registry().function("no_limit") == Some(function))
            {
                binder::with_names(ctx, value, &names)
            } else {
                Ok(value)
            };
        }
    }
    binder::with_names(ctx, problem, &names)
}

pub(super) fn named_node(
    ctx: &Ctx<'_>,
    body: Expr,
    variable: Expr,
    over: Expr,
) -> Result<Expr, Error> {
    let variables = variables(ctx, variable)?;
    let names = variables.iter().map(|&(name, _)| name).collect::<Vec<_>>();
    binder::with_names(ctx, scoped(ctx, body, &variables, over)?, &names)
}

/// Obtain the numerical source without running the symbolic integrator.
#[doc(hidden)]
pub fn pending_integral(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Expr>, Error> {
    if !matches!(ctx.view(e)?, NodeView::Pending(_)) {
        return Ok(None);
    }
    let facts = ctx.facts(e)?;
    let [Some(body), Some(variable), Some(over)] = SLOTS.map(|name| {
        let key = ctx.fact_slot(name)?;
        facts
            .slots
            .iter()
            .find_map(|(k, value)| (*k == key).then_some(Expr::from_bits(value.0)))
    }) else {
        return Ok(None);
    };
    let (body, over) = (ctx.force_tree(body)?, ctx.force_tree(over)?);
    if let Some(path) = curve_pullback(ctx, body, variable, over)?
        && curve_path_covered(ctx, &path)?
    {
        let over = ctx.construct_builtin(B::Tuple, &path.endpoints)?;
        return named_node(ctx, path.integrand, path.parameter, over).map(Some);
    }
    named_node(ctx, body, variable, over).map(Some)
}

/// FTC for a moving bound of an unevaluated integral. Proving continuity
/// on the whole real line is sufficient for existence and for a two-sided
/// derivative; do not mistake a single sample or one-sided domain for it.
fn endpoint_derivative(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(value), Value::Expr(variable)] = args else {
        return Ok(Value::Nothing);
    };
    let value = pending_integral(ctx, *value)?.unwrap_or(*value);
    let value = binder::names(ctx, value)?.map_or(value, |(canonical, _)| canonical);
    let Some((lambda, over, domain)) = one_dimensional(ctx, value)? else {
        return Ok(Value::Nothing);
    };
    let Some(path) = path::Path::read(ctx, over)? else {
        return Ok(Value::Nothing);
    };
    if path.set || !path.real(ctx)? || !matches!(ctx.view(*variable)?, NodeView::Symbol(_)) {
        return Ok(Value::Nothing);
    }
    let (fixed, negative) = if path.b == *variable {
        (path.a, false)
    } else if path.a == *variable {
        (path.b, true)
    } else {
        return Ok(Value::Nothing);
    };
    if path::infinity(ctx, fixed)? != 0
        || verin_rewriting::free_symbols(ctx, fixed)?.contains(variable)
        || verin_rewriting::free_symbols(ctx, lambda)?.contains(variable)
    {
        return Ok(Value::Nothing);
    }
    let line = path::Path {
        a: ctx.construct_builtin(B::NegativeInfinity, &[])?,
        b: ctx.construct_builtin(B::Infinity, &[])?,
        set: false,
    };
    if !line.interior_in(ctx, domain)?
        || !continuity::continuous(ctx, continuity::body(ctx, lambda)?, line, true)?
    {
        return Ok(Value::Nothing);
    }
    let answer = continuity::at(ctx, lambda, *variable)?;
    Ok(Value::Expr(if negative {
        ctx.multiply(ctx.integer(verin_kernel::Integer::from_i64(-1))?, answer)?
    } else {
        answer
    }))
}

fn one_dimensional(ctx: &Ctx<'_>, e: Expr) -> Result<Option<(Expr, Expr, Option<Expr>)>, Error> {
    let NodeView::Call {
        function,
        arguments: [lambda, over, extra @ ..],
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    if ctx.registry().function(crate::INTEGRAL) != Some(function)
        || !matches!(ctx.view(*lambda)?, NodeView::Lambda { arity: 1, .. })
    {
        return Ok(None);
    }
    let domain = match extra {
        [] => None,
        [domains] => match ctx.view(*domains)? {
            NodeView::Call {
                function,
                arguments: [domain],
            } if function == B::Tuple.id() => Some(*domain),
            _ => return Ok(None),
        },
        _ => return Ok(None),
    };
    Ok(Some((*lambda, *over, domain)))
}

/// Integration data for certified quadrature, already checked against
/// the bound variable's declared domain. Absent bounds denote infinities.
#[doc(hidden)]
pub struct NumericPath {
    pub body: Expr,
    pub lower: Option<verin_kernel::Rational>,
    pub upper: Option<verin_kernel::Rational>,
    pub reversed: bool,
}

impl NumericPath {
    /// Bounded real panels and rigorously bounded tails for real linear
    /// exponential, sine, and cosine weights on rational rays.
    #[doc(hidden)]
    pub fn weighted_panels(
        &self,
        ctx: &Ctx<'_>,
        bits: u64,
    ) -> Result<Option<Vec<NumericWavePanel>>, Error> {
        contour::numeric_wave::panels(
            ctx,
            self.body,
            self.lower.as_ref(),
            self.upper.as_ref(),
            bits,
        )
    }

    /// Euler components of an imaginary affine exponential on an improper ray.
    #[doc(hidden)]
    pub fn complex_wave_parts(&self, ctx: &Ctx<'_>) -> Result<Option<[(Expr, bool); 2]>, Error> {
        if self.lower.is_some() && self.upper.is_some() {
            return Ok(None);
        }
        contour::numeric_wave::complex_parts(
            ctx,
            self.body,
            self.lower.is_none() && self.upper.is_none(),
        )
    }

    /// Rational logarithm rays with no branch point or pole on the ray.
    #[doc(hidden)]
    pub fn logarithmic_rays(
        &self,
        ctx: &Ctx<'_>,
        bits: u64,
    ) -> Result<Option<Vec<NumericLogRay>>, Error> {
        contour::numeric_log::rays(
            ctx,
            self.body,
            self.lower.as_ref(),
            self.upper.as_ref(),
            bits,
        )
    }

    /// Rational improper integrals on compact unit panels for certified
    /// quadrature, independent of the symbolic contour result.
    #[doc(hidden)]
    pub fn rational_unit_panels(&self, ctx: &Ctx<'_>) -> Result<Option<Vec<Expr>>, Error> {
        contour::unit_panels(ctx, self.body, self.lower.as_ref(), self.upper.as_ref())
    }
}

#[doc(hidden)]
pub fn numeric_path(ctx: &Ctx<'_>, e: Expr) -> Result<Option<NumericPath>, Error> {
    let e = binder::names(ctx, e)?.map_or(e, |(value, _)| value);
    let Some((lambda, over, domain)) = one_dimensional(ctx, e)? else {
        return Ok(None);
    };
    let body = continuity::body(ctx, lambda)?;
    let Some(path) = path::Path::read(ctx, over)? else {
        return Ok(None);
    };
    let (mut a, mut b) = (path::rational(ctx, path.a)?, path::rational(ctx, path.b)?);
    let (l, r) = (path::infinity(ctx, path.a)?, path::infinity(ctx, path.b)?);
    if (a.is_none() && l == 0)
        || (b.is_none() && r == 0)
        || (l == r && l != 0)
        || !path.interior_in(ctx, domain)?
    {
        return Ok(None);
    }
    let reversed = l > r || matches!((&a, &b), (Some(a), Some(b)) if a > b);
    if reversed {
        if path.set {
            return Ok(None);
        }
        std::mem::swap(&mut a, &mut b);
    }
    Ok(Some(NumericPath {
        body,
        lower: a,
        upper: b,
        reversed,
    }))
}

/// A geometric pullback requires its original guards throughout the closed
/// path. Use the existing continuity certificate to discharge those guards;
/// the ordinary improper integrator must not fill holes in a geometric path.
#[doc(hidden)]
pub fn integrate_on_closed_path(
    ctx: &Ctx<'_>,
    integrand: Expr,
    variable: Expr,
    endpoints: [Expr; 2],
    conditions: &[Expr],
) -> Result<Expr, Error> {
    if ctx.registry().function(crate::INTEGRAL).is_none() {
        return Err(crate::internal("definite integration is not registered"));
    }
    closed_path_integral(
        ctx,
        ctx.guarded(integrand, conditions)?,
        variable,
        endpoints,
        "auto",
    )
}

// Private shape returned by the calculus area's curve-lowering hook.
struct CurvePullback {
    integrand: Expr,
    parameter: Expr,
    endpoints: [Expr; 2],
    sources: Vec<Expr>,
}

fn curve_pullback(
    ctx: &Ctx<'_>,
    body: Expr,
    variable: Expr,
    over: Expr,
) -> Result<Option<CurvePullback>, Error> {
    let unguarded = match ctx.view(over)? {
        NodeView::Guarded { value, .. } => value,
        _ => over,
    };
    let NodeView::Call { function, .. } = ctx.view(unguarded)? else {
        return Ok(None);
    };
    if function == B::Tuple.id() || ctx.registry().function(crate::CURVE_HEAD) != Some(function) {
        return Ok(None);
    }
    let operation = ctx
        .operation(crate::CURVE_PULLBACK)
        .ok_or_else(|| crate::internal("the curve pullback is not registered"))?;
    let Value::List(parts) = ctx.call(
        operation,
        &[Value::Expr(body), Value::Expr(variable), Value::Expr(over)],
    )?
    else {
        return Err(crate::internal(
            "the curve pullback did not return its integration data",
        ));
    };
    let [
        Value::Expr(integrand),
        Value::Expr(parameter),
        Value::Expr(a),
        Value::Expr(b),
        Value::List(sources),
    ] = parts.as_slice()
    else {
        return Err(crate::internal(
            "the curve pullback did not return its integration data",
        ));
    };
    Ok(Some(CurvePullback {
        integrand: *integrand,
        parameter: *parameter,
        endpoints: [*a, *b],
        sources: sources
            .iter()
            .map(|source| match source {
                Value::Expr(e) => Ok(*e),
                _ => Err(crate::internal(
                    "the curve pullback returned an invalid path obligation",
                )),
            })
            .collect::<Result<Vec<_>, _>>()?,
    }))
}

fn curve_path_covered(ctx: &Ctx<'_>, curve: &CurvePullback) -> Result<bool, Error> {
    if !closed_path_covered(ctx, curve.integrand, curve.parameter, curve.endpoints)? {
        return Ok(false);
    }
    let [a, b] = curve.endpoints;
    let path = path::Path { a, b, set: false };
    for &source in &curve.sources {
        let lambda = binder::abstract_body(ctx, source, &[curve.parameter])?;
        if !continuity::continuous(ctx, continuity::body(ctx, lambda)?, path, false)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn closed_path_covered(
    ctx: &Ctx<'_>,
    integrand: Expr,
    variable: Expr,
    endpoints: [Expr; 2],
) -> Result<bool, Error> {
    let NodeView::Guarded { conditions, .. } = ctx.view(integrand)? else {
        return Ok(true);
    };
    let [a, b] = endpoints;
    let (a, b) = if path::proved(ctx, B::Greater, a, b)? {
        (b, a)
    } else {
        (a, b)
    };
    let path = path::Path { a, b, set: false };
    let zero = ctx.integer(verin_kernel::Integer::ZERO)?;
    let condition = ctx.guarded(zero, conditions)?;
    let lambda = binder::abstract_body(ctx, condition, &[variable])?;
    continuity::continuous(ctx, continuity::body(ctx, lambda)?, path, false)
}

fn closed_path_integral(
    ctx: &Ctx<'_>,
    integrand: Expr,
    variable: Expr,
    endpoints: [Expr; 2],
    method: &str,
) -> Result<Expr, Error> {
    let over = ctx.construct_builtin(B::Tuple, &endpoints)?;
    if !closed_path_covered(ctx, integrand, variable, endpoints)? {
        return named_node(ctx, integrand, variable, over);
    }
    integrate(ctx, integrand, variable, method, &Value::Expr(over))
}

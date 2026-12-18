//! Oriented real interval integrals and scoped, as yet unsolved regions.

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, Expr, FactSlotDescriptor, FactValue, Facts, NodeView,
    RegistrationError, RegistryBuilder, Value,
};

mod continuity;
mod path;
mod symbolic;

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

pub(super) fn integrate(ctx: &Ctx<'_>, body: Expr, variable: Expr, method: &str, over: &Value) -> Result<Expr, Error> {
    let variables = variables(ctx, variable)?;
    let over = region(ctx, over)?;
    let body = ctx.force_tree(body)?;
    let over = ctx.force_tree(over)?;
    let problem = scoped(ctx, body, &variables, over)?;
    let names = variables.iter().map(|&(name, _)| name).collect::<Vec<_>>();
    if let [(variable, domain)] = variables.as_slice()
        && let Some(path) = path::Path::read(ctx, over)?
        && let Some(value) = symbolic::integrate(ctx, body, *variable, *domain, path, problem, method)?
    {
        return if matches!(ctx.view(value)?, NodeView::Call { function, .. } if ctx.registry().function("no_limit") == Some(function)) {
            binder::with_names(ctx, value, &names)
        } else { Ok(value) };
    }
    binder::with_names(ctx, problem, &names)
}

pub(super) fn named_node(ctx: &Ctx<'_>, body: Expr, variable: Expr, over: Expr) -> Result<Expr, Error> {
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
    named_node(ctx, ctx.force_tree(body)?, variable, ctx.force_tree(over)?).map(Some)
}

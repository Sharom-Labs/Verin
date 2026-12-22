//! Grouped parameters keep their boundaries in the symbolic call.

use verin_kernel::{
    BuiltinFunction, Construction, Ctx, Error, ErrorKind, Expr, FactBits, Integer, NodeView,
    RuleOutcome, Value,
};

fn invalid(parameter: &'static str, message: &'static str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: parameter.into(),
        },
        message,
    )
}

pub(super) fn operation(ctx: &Ctx<'_>, name: &str, args: &[Value]) -> Result<Value, Error> {
    let tuple = |value: &Value, parameter, pair| -> Result<Value, Error> {
        let Value::List(items) = value else {
            return Err(invalid(parameter, "expected a sequence of scalars"));
        };
        if pair && items.len() != 2 {
            return Err(invalid(
                parameter,
                "expected exactly two upper parameters, one per variable",
            ));
        }
        let parts = items
            .iter()
            .map(|v| {
                if let Value::Expr(e) = v {
                    Ok(*e)
                } else {
                    Err(invalid(parameter, "parameters must be scalar expressions"))
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Value::Expr(
            ctx.construct_builtin(BuiltinFunction::Tuple, &parts)?,
        ))
    };
    match (name, args) {
        ("hypergeometric", [z, a, b]) => super::construct_notation(
            ctx,
            name,
            3,
            &[
                z.clone(),
                tuple(a, "upper", false)?,
                tuple(b, "lower", false)?,
            ],
        ),
        ("appell_f1", [x, y, a, upper, c]) => super::construct_notation(
            ctx,
            name,
            5,
            &[
                x.clone(),
                y.clone(),
                a.clone(),
                tuple(upper, "upper_per_variable", true)?,
                c.clone(),
            ],
        ),
        _ => Err(invalid("arguments", "unexpected hypergeometric arguments")),
    }
}

fn tuple<'w>(ctx: &Ctx<'w>, expr: Expr, name: &'static str) -> Result<&'w [Expr], Error> {
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(expr)?
        && function == BuiltinFunction::Tuple.id()
    {
        return Ok(arguments);
    }
    Err(invalid(name, "expected a tuple of scalar parameters"))
}

pub(super) fn construct_hypergeometric(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let &[z, upper, lower] = c.arguments() else {
        unreachable!("the function descriptor checks arity");
    };
    let ctx = c.ctx();
    let (upper, lower) = (tuple(ctx, upper, "upper")?, tuple(ctx, lower, "lower")?);
    if upper.is_empty() && lower.is_empty() && ctx.facts(z)?.is_finite_scalar() {
        return Ok(RuleOutcome::Replace(
            ctx.construct_builtin(BuiltinFunction::Exp, &[z])?,
        ));
    }
    if upper.len() <= lower.len() + 1 && ctx.facts(z)?.bits.contains(FactBits::ZERO) {
        for &value in upper {
            if !ctx.facts(value)?.is_finite_scalar() {
                return Ok(RuleOutcome::Keep);
            }
        }
        for &value in lower {
            if !ctx.facts(value)?.bits.contains(FactBits::POSITIVE) {
                return Ok(RuleOutcome::Keep);
            }
        }
        return Ok(RuleOutcome::Replace(ctx.integer(Integer::ONE)?));
    }
    Ok(RuleOutcome::Keep)
}

pub(super) fn construct_appell(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let &[x, y, a, bs, lower] = c.arguments() else {
        unreachable!("the function descriptor checks arity");
    };
    let ctx = c.ctx();
    let &[b1, b2] = tuple(ctx, bs, "upper_per_variable")? else {
        return Err(invalid(
            "upper_per_variable",
            "expected exactly two upper parameters, one per variable",
        ));
    };
    if !ctx.facts(lower)?.bits.contains(FactBits::POSITIVE) {
        return Ok(RuleOutcome::Keep);
    }
    for value in [a, b1, b2] {
        if !ctx.facts(value)?.is_finite_scalar() {
            return Ok(RuleOutcome::Keep);
        }
    }
    let (x_zero, y_zero) = (
        ctx.facts(x)?.bits.contains(FactBits::ZERO),
        ctx.facts(y)?.bits.contains(FactBits::ZERO),
    );
    let (arg, b) = if x_zero {
        (y, b2)
    } else if y_zero {
        (x, b1)
    } else {
        return Ok(RuleOutcome::Keep);
    };
    let upper = ctx.construct_builtin(BuiltinFunction::Tuple, &[a, b])?;
    let lower = ctx.construct_builtin(BuiltinFunction::Tuple, &[lower])?;
    let gauss = ctx
        .registry()
        .function("hypergeometric")
        .expect("registered hypergeometric function");
    Ok(RuleOutcome::Replace(
        ctx.construct(gauss, &[arg, upper, lower])?,
    ))
}

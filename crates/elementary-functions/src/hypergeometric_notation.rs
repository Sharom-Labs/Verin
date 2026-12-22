//! Grouped parameters keep their boundaries in the symbolic call.

use verin_kernel::{
    BuiltinFunction, Construction, Ctx, Error, ErrorKind, Expr, NodeView, RuleOutcome, Value,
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
    let &[_, a, b] = c.arguments() else {
        unreachable!("the function descriptor checks arity")
    };
    tuple(c.ctx(), a, "upper")?;
    tuple(c.ctx(), b, "lower")?;
    Ok(RuleOutcome::Keep)
}

pub(super) fn construct_appell(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let &[_, _, _, bs, _] = c.arguments() else {
        unreachable!("the function descriptor checks arity")
    };
    if tuple(c.ctx(), bs, "upper_per_variable")?.len() != 2 {
        return Err(invalid(
            "upper_per_variable",
            "expected exactly two upper parameters, one per variable",
        ));
    }
    Ok(RuleOutcome::Keep)
}

//! Structural information for differentiating a pending antiderivative.

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, FactValue, Facts, NodeView, Value};

pub(crate) const BODY: &str = "integrate.derivative_body";
pub(crate) const VARIABLE: &str = "integrate.derivative_variable";

pub(crate) fn facts(ctx: &Ctx<'_>, _: &str, args: &[Value]) -> Result<Facts, Error> {
    let mut facts = Facts::default();
    let args = match args {
        [indefinite @ .., Value::Nothing] => indefinite,
        [
            Value::Expr(body),
            variable @ (Value::Expr(_) | Value::List(_)),
            Value::Text(method),
            over,
        ] => {
            let variable = crate::definite::bound_argument(ctx, variable)?;
            return crate::definite::pending_facts(ctx, *body, variable, method, over);
        }
        _ => args,
    };
    let [
        Value::Expr(body),
        Value::Expr(variable),
        Value::Text(method),
    ] = args
    else {
        return Ok(facts);
    };
    if !matches!(method.as_str(), "auto" | "power_rule")
        || !matches!(ctx.view(*variable)?, NodeView::Symbol(_))
        || !ctx.facts(*variable)?.is_finite_scalar()
        || verin_rewriting::unit_hooks::has_slots(ctx, *variable)?
    {
        return Ok(facts);
    }
    let value = match ctx.view(*body)? {
        NodeView::Guarded { value, .. } => value,
        _ => *body,
    };
    // No negative exponents, branch-sensitive functions, other parameters,
    // or large/deep cases. Linearity and the positive-integer power rule
    // apply everywhere the original guards hold.
    if !polynomial(ctx, value, *variable, &mut 32)? {
        return Ok(facts);
    }
    for (name, e) in [(BODY, *body), (VARIABLE, *variable)] {
        if let Some(slot) = ctx.fact_slot(name) {
            facts.slots.push((slot, FactValue(e.to_bits())));
        }
    }
    Ok(facts)
}

fn polynomial(ctx: &Ctx<'_>, value: Expr, variable: Expr, left: &mut usize) -> Result<bool, Error> {
    if *left == 0 {
        return Ok(false);
    }
    *left -= 1;
    Ok(match ctx.view(value)? {
        NodeView::Integer(n) => n.to_i64().is_some(),
        NodeView::Rational(n) => {
            n.numerator().to_i64().is_some() && n.denominator().to_i64().is_some()
        }
        NodeView::Symbol(_) => value == variable,
        NodeView::Call {
            function,
            arguments: [base, exponent],
        } if function == F::Power.id() => {
            *base == variable
                && matches!(ctx.view(*exponent)?, NodeView::Integer(n) if n.to_i64().is_some_and(|n| (0..256).contains(&n)))
        }
        NodeView::Call {
            function,
            arguments,
        } if function == F::Add.id() || function == F::Multiply.id() => {
            for &arg in arguments {
                if !polynomial(ctx, arg, variable, left)? {
                    return Ok(false);
                }
            }
            true
        }
        _ => false,
    })
}

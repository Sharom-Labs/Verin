//! Set operations: decide finite membership where possible, retaining an
//! expression for any set difference or intersection not decided here.

use verin_core_functions::decide;
use verin_kernel::{
    BuiltinFunction as F, Construction, Ctx, Decorations, Error, Expr, FunctionDescriptor,
    FunctionProperties, NodeView, PropertyValue, RegistrationError, RegistryBuilder, RuleOutcome,
    Truth, Value,
};

use crate::{finite::FINITE_SET, functions::invalid};

const INTERSECTION: &str = "intersection";
const DIFFERENCE: &str = "difference";

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    for (name, construct) in [
        (INTERSECTION, intersection as verin_kernel::ConstructRule),
        (DIFFERENCE, difference),
    ] {
        let id = builder.function(FunctionDescriptor {
            name: name.into(),
            decorations: Decorations::default(),
            arity: Some(2),
            properties: FunctionProperties::default(),
            construct: Some(construct),
            facts: None,
        })?;
        let container = builder.property_key(verin_core_functions::DEFINED_WITH_ARGUMENTS);
        builder.function_property(id, container, PropertyValue::Flag(true))?;
    }
    builder.operation("interval", interval_operation)?;
    builder.operation("finite_set", finite_operation)?;
    builder.operation("image_set", image_operation)?;
    builder.operation("union", union_operation)?;
    builder.operation(INTERSECTION, intersection_operation)?;
    builder.operation(DIFFERENCE, difference_operation)
}

fn interval_operation(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [
        Value::Expr(lo),
        Value::Expr(hi),
        Value::Bool(left),
        Value::Bool(right),
    ] = args
    else {
        return Err(invalid(
            "arguments",
            "an interval takes two endpoints and two Boolean flags",
        ));
    };
    let flag = |open| ctx.construct_builtin(if open { F::True } else { F::False }, &[]);
    named(
        ctx,
        crate::interval::NAME,
        &[*lo, *hi, flag(*left)?, flag(*right)?],
    )
    .map(Value::Expr)
}

fn finite_operation(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [Value::List(members)] = args else {
        return Err(invalid(
            "members",
            "a finite set takes a list of expressions",
        ));
    };
    let members = members
        .iter()
        .map(|element| match element {
            Value::Expr(e) => Ok(*e),
            _ => Err(invalid("members", "a finite set's members are expressions")),
        })
        .collect::<Result<Vec<_>, _>>()?;
    named(ctx, FINITE_SET, &members).map(Value::Expr)
}

fn image_operation(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [element, Value::List(parameters), condition] = args else {
        return Err(invalid(
            "arguments",
            "use ImageSet(element, t, where=condition)",
        ));
    };
    fn expression(ctx: &Ctx<'_>, value: &Value) -> Result<Expr, Error> {
        match value {
            Value::Expr(e) => Ok(*e),
            Value::List(items) => {
                let elements = items
                    .iter()
                    .map(|v| expression(ctx, v))
                    .collect::<Result<Vec<_>, _>>()?;
                ctx.construct_builtin(F::Tuple, &elements)
            }
            _ => Err(invalid(
                "element",
                "use an expression or tuple of expressions",
            )),
        }
    }
    if parameters.is_empty() {
        return Err(invalid(
            "parameters",
            "provide at least one parameter symbol",
        ));
    }
    let mut values = vec![expression(ctx, element)?];
    for parameter in parameters {
        let Value::Expr(parameter) = parameter else {
            return Err(invalid("parameters", "parameters must be symbols"));
        };
        if !matches!(ctx.view(*parameter)?, NodeView::Symbol(_)) {
            return Err(invalid("parameters", "parameters must be symbols"));
        }
        values.push(*parameter);
    }
    match condition {
        Value::Expr(condition) if crate::finite::is_condition(ctx, *condition)? => {
            values.push(*condition)
        }
        Value::Nothing => (),
        _ => {
            return Err(invalid(
                "where",
                "use a condition, such as t.not_equal_to(0)",
            ));
        }
    }
    named(ctx, crate::finite::IMAGE_SET, &values).map(Value::Expr)
}

fn union_operation(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    operation(ctx, crate::finite::UNION, args)
}
fn intersection_operation(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    operation(ctx, INTERSECTION, args)
}
fn difference_operation(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    operation(ctx, DIFFERENCE, args)
}

fn operation(ctx: &Ctx<'_>, name: &str, args: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(a), Value::Expr(b)] = args else {
        return Err(invalid(
            "arguments",
            "a set operation takes two sets, such as Reals and Integers",
        ));
    };
    for (set, parameter) in [(*a, "set"), (*b, "other")] {
        if !is_set(ctx, set)? {
            return Err(invalid(
                parameter,
                "use a set, such as Reals or FiniteSet(1, 2)",
            ));
        }
    }
    named(ctx, name, &[*a, *b]).map(Value::Expr)
}

fn is_set(ctx: &Ctx<'_>, mut e: Expr) -> Result<bool, Error> {
    loop {
        match ctx.view(e)? {
            NodeView::Guarded { value, .. } => e = value,
            NodeView::Call { function, .. } => {
                let Some(descriptor) = ctx.registry().function_descriptor(function) else {
                    return Ok(false);
                };
                let name = descriptor.name.as_str();
                return Ok(matches!(
                    name,
                    crate::interval::NAME
                        | FINITE_SET
                        | crate::finite::UNION
                        | crate::finite::IMAGE_SET
                        | INTERSECTION
                        | DIFFERENCE
                        | "solve"
                ) || ctx.domain_facts(e).is_ok_and(|facts| facts.is_some()));
            }
            _ => return Ok(false),
        }
    }
}

fn named(ctx: &Ctx<'_>, name: &str, arguments: &[Expr]) -> Result<Expr, Error> {
    let function = ctx
        .registry()
        .function(name)
        .ok_or_else(|| invalid("set", format!("{name} is not registered")))?;
    ctx.construct(function, arguments)
}

fn intersection(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    filter(construction, true)
}
fn difference(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    filter(construction, false)
}

fn filter(
    construction: &mut Construction<'_, '_>,
    intersection: bool,
) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let &[a, b] = construction.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    if a == b {
        return Ok(RuleOutcome::Replace(if intersection {
            a
        } else {
            named(ctx, FINITE_SET, &[])?
        }));
    }
    let finite = |set| {
        Ok::<_, Error>(match ctx.view(set)? {
            NodeView::Call {
                function,
                arguments,
            } if Some(function) == ctx.registry().function(FINITE_SET) => Some(arguments),
            _ => None,
        })
    };
    let first = finite(a)?;
    let second = finite(b)?;
    let (members, other) = match (first, second) {
        (Some([]), _) => return Ok(RuleOutcome::Replace(a)),
        (_, Some([])) => return Ok(RuleOutcome::Replace(if intersection { b } else { a })),
        (Some(members), _) => (members, b),
        (None, Some(members)) if intersection => (members, a),
        _ => return Ok(RuleOutcome::Keep),
    };
    let mut out = Vec::new();
    for &member in members {
        let contains = decide(ctx, ctx.construct_builtin(F::Element, &[member, other])?)?;
        match contains {
            Truth::True if intersection => out.push(member),
            Truth::False if !intersection => out.push(member),
            Truth::True | Truth::False => (),
            Truth::Unknown | Truth::UnknownWith(_) => return Ok(RuleOutcome::Keep),
        }
    }
    Ok(RuleOutcome::Replace(named(ctx, FINITE_SET, &out)?))
}

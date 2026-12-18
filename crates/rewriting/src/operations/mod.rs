//! The dispatched operations: values in, values out. Arguments arrive in
//! declaration order (see `crates/declarations/src/areas/rewriting.rs`).

use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, RegistrationError, RegistryBuilder, Value,
};

use crate::replace::{Order, ReplaceOptions, replace_matching};
use crate::rule::{as_equation, is_rule, rule};
use crate::rule_set::RuleSet;
use crate::variable::{PatternVariableOptions, pattern_variable, pattern_variables};

mod structure;

pub(crate) const NAMES: &[&str] = &[
    "as_equation",
    "free_symbols",
    "hold",
    "is_complete",
    "lift_repeated",
    "operation_count",
    "pattern_variable",
    "pattern_variables",
    "replace_matching",
    "rule",
    "substitute",
    "substitute_exact",
];

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.operation("as_equation", as_equation_operation)?;
    builder.operation("hold", hold_operation)?;
    builder.operation("pattern_variable", pattern_variable_operation)?;
    builder.operation("pattern_variables", pattern_variables_operation)?;
    builder.operation("replace_matching", replace_matching_operation)?;
    builder.operation("rule", rule_operation)?;
    structure::register(builder)
}

pub(super) fn invalid(parameter: &str, message: &str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: parameter.into(),
        },
        message.to_string(),
    )
}

pub(super) fn expression(value: &Value, parameter: &str) -> Result<Expr, Error> {
    match value {
        Value::Expr(e) => Ok(*e),
        _ => Err(invalid(parameter, "expected an expression")),
    }
}

fn optional(value: &Value, parameter: &str) -> Result<Option<Expr>, Error> {
    match value {
        Value::Nothing => Ok(None),
        other => expression(other, parameter).map(Some),
    }
}

fn text<'v>(value: &'v Value, parameter: &str) -> Result<&'v str, Error> {
    match value {
        Value::Text(text) => Ok(text),
        _ => Err(invalid(parameter, "expected text")),
    }
}

fn placeholder_options(values: &[Value]) -> Result<PatternVariableOptions, Error> {
    let [domain, matches, default] = values else {
        return Err(invalid("options", "expected domain, matches, and default"));
    };
    Ok(PatternVariableOptions {
        domain: optional(domain, "domain")?,
        matches: optional(matches, "matches")?,
        default: optional(default, "default")?,
    })
}

fn hold_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [piece] = arguments else {
        return Err(invalid("expression", "hold takes one expression"));
    };
    ctx.construct_builtin(BuiltinFunction::Hold, &[expression(piece, "expression")?])
        .map(Value::Expr)
}

fn pattern_variable_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [name, options @ ..] = arguments else {
        return Err(invalid("name", "pattern_variable takes a name"));
    };
    let e = pattern_variable(ctx, text(name, "name")?, placeholder_options(options)?)?;
    Ok(Value::Expr(e))
}

fn pattern_variables_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [names, options @ ..] = arguments else {
        return Err(invalid("names", "pattern_variables takes names"));
    };
    let list = pattern_variables(ctx, text(names, "names")?, placeholder_options(options)?)?;
    Ok(Value::List(list.into_iter().map(Value::Expr).collect()))
}

fn rule_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [pattern, becomes, condition] = arguments else {
        return Err(invalid(
            "pattern",
            "rule takes a pattern, becomes, and a condition",
        ));
    };
    let e = rule(
        ctx,
        expression(pattern, "pattern")?,
        expression(becomes, "becomes")?,
        optional(condition, "condition")?,
    )?;
    Ok(Value::Expr(e))
}

fn as_equation_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [rule] = arguments else {
        return Err(invalid("rule", "as_equation takes a rule"));
    };
    Ok(Value::Expr(as_equation(ctx, expression(rule, "rule")?)?))
}

fn replace_matching_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [e, rules, becomes, condition, repeat, order, maximum_steps] = arguments else {
        return Err(invalid("rules", "replace_matching takes seven arguments"));
    };
    let e = expression(e, "expression")?;
    let mut list = match rules {
        Value::List(items) => items
            .iter()
            .map(|item| expression(item, "rules"))
            .collect::<Result<Vec<Expr>, Error>>()?,
        other => vec![expression(other, "rules")?],
    };
    match (
        optional(becomes, "becomes")?,
        optional(condition, "condition")?,
    ) {
        (Some(becomes), condition) => {
            let [pattern] = list[..] else {
                return Err(invalid(
                    "rules",
                    "with becomes=, give one pattern, such as e.replace_matching(log(a * b), becomes=log(a) + log(b))",
                ));
            };
            list = vec![rule(ctx, pattern, becomes, condition)?];
        }
        (None, Some(_)) => {
            return Err(invalid(
                "condition",
                "a condition needs becomes=; or put it in the rule: Rule(pattern, becomes=..., where=...)",
            ));
        }
        (None, None) => {}
    }
    for &item in &list {
        if !is_rule(ctx, item)? {
            return Err(invalid(
                "rules",
                "expected rules; to replace a pattern, also pass becomes=",
            ));
        }
    }
    let Value::Bool(repeat) = repeat else {
        return Err(invalid("repeat", "expected true or false"));
    };
    let order = match text(order, "order")? {
        "outermost" => Order::Outermost,
        "innermost" => Order::Innermost,
        other => {
            return Err(invalid(
                "order",
                &format!("'{other}' is not an order; did you mean 'outermost' or 'innermost'?"),
            ));
        }
    };
    let Value::Integer(maximum_steps) = maximum_steps else {
        return Err(invalid("maximum_steps", "expected an integer"));
    };
    let maximum_steps = match maximum_steps.to_i64() {
        Some(steps) if steps >= 0 => steps as u64,
        _ if maximum_steps.is_negative() => {
            return Err(invalid(
                "maximum_steps",
                "the step bound cannot be negative",
            ));
        }
        _ => u64::MAX,
    };
    let rules = RuleSet::from_rules(ctx, &list)?;
    let options = ReplaceOptions {
        repeat: *repeat,
        maximum_steps,
        order,
    };
    Ok(Value::Expr(replace_matching(ctx, e, &rules, options)?))
}

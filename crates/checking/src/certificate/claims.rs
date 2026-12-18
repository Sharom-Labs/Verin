//! The claim each certified operation makes, as a condition.

use verin_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, Value};

/// The claim of `operation` called on `inputs` with result `output`:
/// `simplify`, `expand`, `factor`, `cancel`, `together`:
/// `equal(expression, result)`; `assume`:
/// `implies(condition, equal(expression, result))`; `replace_matching`:
/// `implies(and(rule equations...), equal(expression, result))`, the rules'
/// equations from `as_equation` (a user rule need not be true). Guards
/// float up, so the claim is asserted where they hold.
pub fn claim(
    ctx: &Ctx<'_>,
    operation: &str,
    inputs: &[Value],
    output: &Value,
) -> Result<Expr, Error> {
    let equal =
        |left: Expr, right: Expr| ctx.construct_builtin(BuiltinFunction::Equal, &[left, right]);
    match (operation, inputs, output) {
        (
            "expand" | "factor" | "cancel" | "together",
            [Value::Expr(expression)],
            Value::Expr(result),
        )
        | ("simplify", [Value::Expr(expression), ..], Value::Expr(result)) => {
            equal(*expression, *result)
        }
        (
            "assume",
            [Value::Expr(expression), Value::Expr(condition)]
            | [
                Value::Expr(expression),
                Value::Expr(condition),
                Value::Bool(_),
            ],
            Value::Expr(result),
        ) => {
            let equation = equal(*expression, *result)?;
            ctx.construct_builtin(BuiltinFunction::Implies, &[*condition, equation])
        }
        ("replace_matching", [Value::Expr(expression), rules, rest @ ..], Value::Expr(result)) => {
            let mut rules: Vec<Expr> = match rules {
                Value::List(items) => items
                    .iter()
                    .filter_map(|item| match item {
                        Value::Expr(e) => Some(*e),
                        _ => None,
                    })
                    .collect(),
                Value::Expr(e) => vec![*e],
                _ => Vec::new(),
            };
            // With `becomes=`, the one pattern and `becomes` make the rule.
            if let [Value::Expr(becomes), condition, ..] = rest
                && let [pattern] = rules[..]
            {
                let made = ctx.call_named(
                    "rule",
                    &[
                        Value::Expr(pattern),
                        Value::Expr(*becomes),
                        condition.clone(),
                    ],
                )?;
                if let Value::Expr(made) = made {
                    rules = vec![made];
                }
            }
            let mut equations = Vec::with_capacity(rules.len());
            for rule in rules {
                if let Value::Expr(equation) =
                    ctx.call_named("as_equation", &[Value::Expr(rule)])?
                {
                    equations.push(equation);
                }
            }
            let hypothesis = ctx.construct_builtin(BuiltinFunction::And, &equations)?;
            let equation = equal(*expression, *result)?;
            ctx.construct_builtin(BuiltinFunction::Implies, &[hypothesis, equation])
        }
        _ => Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "operation".into(),
            },
            format!(
                "there is no rewrite_chain claim for a call of '{operation}' with these values"
            ),
        )),
    }
}

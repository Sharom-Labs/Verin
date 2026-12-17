//! The claim each certified operation makes, as a condition.

use cedar_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, Value};

/// The claim of `operation` called on `inputs` with result `output`:
/// `simplify`: `equal(expression, result)`; `assume`:
/// `implies(condition, equal(expression, result))`. Guards float up, so
/// the claim is asserted where they hold.
pub fn claim(
    ctx: &Ctx<'_>,
    operation: &str,
    inputs: &[Value],
    output: &Value,
) -> Result<Expr, Error> {
    let equal =
        |left: Expr, right: Expr| ctx.construct_builtin(BuiltinFunction::Equal, &[left, right]);
    match (operation, inputs, output) {
        ("simplify", [Value::Expr(expression)], Value::Expr(result)) => equal(*expression, *result),
        ("assume", [Value::Expr(expression), Value::Expr(condition)], Value::Expr(result)) => {
            let equation = equal(*expression, *result)?;
            ctx.construct_builtin(BuiltinFunction::Implies, &[*condition, equation])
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

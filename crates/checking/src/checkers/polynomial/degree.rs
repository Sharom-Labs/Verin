//! The `degree` checker and certificate: the reference reading recomputes
//! the total degree in the listed variables exactly (`CedarProved`), or
//! refutes it.

use cedar_kernel::{BuiltinFunction, Ctx, Error, EvidenceLevel, Expr, NodeView, Value};

use super::reading::Atoms;
use super::split;
use super::variable::refuted_exactly;

/// `degree(expression, variables) = degree`.
pub(crate) fn check_degree(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let ([Value::Expr(expression), Value::List(items)], Value::Integer(degree)) = (inputs, output)
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let mut variables = Vec::with_capacity(items.len());
    for item in items {
        let Value::Expr(variable) = item else {
            return Ok(EvidenceLevel::Unsupported);
        };
        variables.push(*variable);
    }
    let Some(claimed) = degree.to_i64() else {
        return Ok(EvidenceLevel::Unsupported);
    };
    check(ctx, *expression, &variables, claimed, || {
        super::tuple_claim(ctx, inputs, output)
    })
}

/// A `degree` payload: `[expression, tuple(variables...), degree]`.
pub(crate) fn check_degree_payload(
    ctx: &Ctx<'_>,
    payload: &[Expr],
) -> Result<EvidenceLevel, Error> {
    let &[expression, variables, degree] = payload else {
        return Ok(EvidenceLevel::Failed);
    };
    let (
        NodeView::Call {
            function,
            arguments: variables,
        },
        NodeView::Integer(degree),
    ) = (ctx.view(variables)?, ctx.view(degree)?)
    else {
        return Ok(EvidenceLevel::Failed);
    };
    let Some(claimed) = degree.to_i64() else {
        return Ok(EvidenceLevel::Failed);
    };
    if function != BuiltinFunction::Tuple.id() {
        return Ok(EvidenceLevel::Failed);
    }
    check(ctx, expression, variables, claimed, || {
        ctx.construct_builtin(BuiltinFunction::Tuple, payload)
    })
}

fn check(
    ctx: &Ctx<'_>,
    expression: Expr,
    variables: &[Expr],
    claimed: i64,
    claim: impl FnOnce() -> Result<Expr, Error>,
) -> Result<EvidenceLevel, Error> {
    let (value, _) = split(ctx, expression)?;
    let atoms = Atoms::of(ctx, &[value])?;
    let Some(polynomial) = atoms.polynomial(ctx, value)? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    if polynomial.is_zero() {
        return Ok(EvidenceLevel::Unsupported);
    }
    // A variable inside another atom (`x^5000`, `sin(x)`) is not decided
    // here (B8 in docs/design/checker-extraction.md).
    for &variable in variables {
        if atoms.hides(ctx, variable)? {
            return Ok(EvidenceLevel::Unsupported);
        }
    }
    // A variable that is not an atom of the expression does not occur.
    let mut indices: Vec<usize> = variables
        .iter()
        .filter_map(|&variable| atoms.index_of(variable))
        .collect();
    indices.sort_unstable();
    indices.dedup();
    let degree = polynomial.total_degree_in(&indices);
    if i64::try_from(degree).ok() == Some(claimed) {
        Ok(EvidenceLevel::CedarProved)
    } else {
        Err(refuted_exactly(claim()?, "a degree"))
    }
}

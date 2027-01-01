//! Exact first derivatives via the extracted Euler field checker; otherwise
//! the `taylor_at_points` checker of `derivative` and `jacobian`: at
//! sample points, the claimed derivative's value must equal the input's
//! derivative computed independently, by forward-mode Taylor arithmetic on
//! the input (see [`taylor`]). Finite differences would prove nothing; these
//! values are exact (complex rationals) or guaranteed boxes, so one wrong
//! rule is refuted at the first point where it differs.
//!
//! Points where the input or its derivative is undefined, or not
//! evaluable, say nothing; a point where the claimed result is undefined
//! but the derivative exists refutes it (a guard too strict).

pub(crate) mod antiderivative;
mod components;
pub(crate) mod obstruction;
pub mod series;
pub(crate) mod taylor;

pub use antiderivative::ANTIDERIVATIVE;

use verin_kernel::{
    BuiltinFunction, Ctx, Error, EvidenceLevel, Expr, FactBits, NodeView, StandardDomain, Value,
};

use super::Checks;
use super::evaluate::{Evaluation, Evaluator};
use super::matrices::rows;
use super::polynomial::euler::derivative::{self, Claim as ExactClaim};
use super::sampling::{Verdict, check_at_points};
use super::{agrees, finish, split_guards};
use taylor::Taylor;

/// The precision that decides whether a part has a value where a
/// derivative seems wrong.
const BOX_BITS: u64 = 128;

/// The checker's name, as the declarations spell it.
pub const TAYLOR_AT_POINTS: &str = "taylor_at_points";
/// A derivative: payload `[expression, variable, order, result]` (version 1).
pub const DERIVATIVE: &str = "derivative";
/// A Jacobian: payload `[matrix, tuple(variables...), result]` (version 1).
pub const JACOBIAN: &str = "jacobian";

pub(crate) const CHECKS: Checks = Checks {
    verified: true,
    operations: &[("derivative", TAYLOR_AT_POINTS, Some(check_derivative))],
    certificates: &[(
        DERIVATIVE,
        Some(|ctx, c| check_derivative_payload(ctx, &c.payload, c.claim)),
    )],
};

pub(crate) const JACOBIAN_CHECKS: Checks = Checks {
    verified: true,
    operations: &[("jacobian", TAYLOR_AT_POINTS, Some(check_jacobian))],
    certificates: &[(
        JACOBIAN,
        Some(|ctx, c| check_jacobian_payload(ctx, &c.payload, c.claim)),
    )],
};

/// One claimed derivative: `result = d^order expression / d variable^order`.
struct Claim {
    expression: Expr,
    variable: Expr,
    order: usize,
    result: Expr,
}

/// The order as a machine integer (orders beyond this are not checked).
const LARGEST_ORDER: i64 = 64;

pub(crate) fn check_derivative(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let (
        [
            Value::Expr(expression),
            Value::Expr(variable),
            Value::Integer(order),
        ],
        Value::Expr(result),
    ) = (inputs, output)
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let Some(order) = order
        .to_i64()
        .filter(|order| (0..=LARGEST_ORDER).contains(order))
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    check_derivative_claim(ctx, *expression, *variable, order as usize, *result, || {
        statement(ctx, inputs, output)
    })
}

pub(crate) fn check_jacobian(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let ([Value::Expr(matrix), Value::List(variables)], Value::Expr(result)) = (inputs, output)
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let mut symbols = Vec::with_capacity(variables.len());
    for variable in variables {
        let Value::Expr(variable) = variable else {
            return Ok(EvidenceLevel::Unsupported);
        };
        symbols.push(*variable);
    }
    check_jacobian_claim(ctx, *matrix, &symbols, *result, || {
        statement(ctx, inputs, output)
    })
}

/// The claim of a call, as certificates state it: `tuple(inputs...,
/// output)` (lists of variables as tuples).
pub(super) fn statement(ctx: &Ctx<'_>, inputs: &[Value], output: &Value) -> Result<Expr, Error> {
    let mut items = Vec::with_capacity(inputs.len() + 1);
    for value in inputs.iter().chain([output]) {
        items.push(match value {
            Value::Expr(e) => *e,
            Value::Integer(n) => ctx.integer(n.clone())?,
            Value::List(list) => {
                let elements: Vec<Expr> = list
                    .iter()
                    .filter_map(|item| match item {
                        Value::Expr(e) => Some(*e),
                        _ => None,
                    })
                    .collect();
                ctx.claim_call(BuiltinFunction::Tuple, &elements)?
            }
            _ => continue,
        });
    }
    ctx.claim_call(BuiltinFunction::Tuple, &items)
}

/// Checks a `derivative` certificate's payload.
pub(crate) fn check_derivative_payload(
    ctx: &Ctx<'_>,
    payload: &[Expr],
    statement: Expr,
) -> Result<EvidenceLevel, Error> {
    let &[expression, variable, order, result] = payload else {
        return Ok(EvidenceLevel::Failed);
    };
    let order = match ctx.view(order)? {
        NodeView::Integer(order) => order.to_i64(),
        _ => None,
    };
    let Some(order) = order.filter(|order| (0..=LARGEST_ORDER).contains(order)) else {
        return Ok(EvidenceLevel::Failed);
    };
    check_derivative_claim(ctx, expression, variable, order as usize, result, || {
        Ok(statement)
    })
}

/// Checks a `jacobian` certificate's payload.
pub(crate) fn check_jacobian_payload(
    ctx: &Ctx<'_>,
    payload: &[Expr],
    statement: Expr,
) -> Result<EvidenceLevel, Error> {
    let &[matrix, variables, result] = payload else {
        return Ok(EvidenceLevel::Failed);
    };
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(variables)?
    else {
        return Ok(EvidenceLevel::Failed);
    };
    if function != verin_kernel::BuiltinFunction::Tuple.id() {
        return Ok(EvidenceLevel::Failed);
    }
    check_jacobian_claim(ctx, matrix, arguments, result, || Ok(statement))
}

fn check_derivative_claim(
    ctx: &Ctx<'_>,
    expression: Expr,
    variable: Expr,
    order: usize,
    result: Expr,
    statement: impl FnOnce() -> Result<Expr, Error>,
) -> Result<EvidenceLevel, Error> {
    if order == 1 && derivative::exact(ExactClaim::Derivative, ctx, expression, variable, result)? {
        return Ok(EvidenceLevel::VerinProved);
    }
    // A matrix is differentiated entry by entry; its guards apply to all.
    let (input_value, input_guards) = split_guards(ctx, expression)?;
    let (output_value, output_guards) = split_guards(ctx, result)?;
    let claims = match (rows(ctx, input_value)?, rows(ctx, output_value)?) {
        (Some(input_rows), Some(output_rows)) => {
            let columns = input_rows.first().map_or(0, |row| row.len());
            if input_rows.len() != output_rows.len()
                || input_rows
                    .iter()
                    .chain(&output_rows)
                    .any(|row| row.len() != columns)
            {
                return Ok(EvidenceLevel::Failed);
            }
            let inputs: Vec<Expr> = input_rows.concat();
            let outputs: Vec<Expr> = output_rows.concat();
            if order == 1
                && input_guards.is_empty()
                && output_guards.is_empty()
                && exact_grid(
                    ctx,
                    input_rows.len(),
                    columns,
                    inputs.iter().zip(&outputs).map(|(&f, &y)| (f, variable, y)),
                )?
            {
                return Ok(EvidenceLevel::VerinProved);
            }
            let mut claims = Vec::with_capacity(inputs.len());
            for (input, output) in inputs.into_iter().zip(outputs) {
                claims.push(Claim {
                    expression: with(ctx, input, input_guards)?,
                    variable,
                    order,
                    result: with(ctx, output, output_guards)?,
                });
            }
            claims
        }
        (None, None) => vec![Claim {
            expression,
            variable,
            order,
            result,
        }],
        _ => return Ok(EvidenceLevel::Failed),
    };
    check_claims(ctx, &[expression, variable, result], &claims, statement)
        .map(super::sampled_evidence)
}

fn check_jacobian_claim(
    ctx: &Ctx<'_>,
    matrix: Expr,
    variables: &[Expr],
    result: Expr,
    statement: impl FnOnce() -> Result<Expr, Error>,
) -> Result<EvidenceLevel, Error> {
    let (input_value, input_guards) = split_guards(ctx, matrix)?;
    let (output_value, output_guards) = split_guards(ctx, result)?;
    let functions = if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(input_value)?
        && Some(function) == ctx.registry().function("Vector")
    {
        std::borrow::Cow::Borrowed(arguments)
    } else if let Some(input_rows) = rows(ctx, input_value)? {
        if input_rows.len() != 1 && input_rows.iter().any(|row| row.len() != 1) {
            return Ok(EvidenceLevel::Failed);
        }
        std::borrow::Cow::Owned(input_rows.concat())
    } else {
        return Ok(EvidenceLevel::Failed);
    };
    let Some(output_rows) = rows(ctx, output_value)? else {
        return Ok(if functions.is_empty() {
            EvidenceLevel::Unsupported
        } else {
            EvidenceLevel::Failed
        });
    };
    let n = variables.len();
    if output_rows.len() != functions.len() || output_rows.iter().any(|row| row.len() != n) {
        return Ok(EvidenceLevel::Failed);
    }
    if input_guards.is_empty()
        && output_guards.is_empty()
        && exact_grid(
            ctx,
            functions.len(),
            n,
            functions.iter().zip(&output_rows).flat_map(|(&f, row)| {
                variables
                    .iter()
                    .zip(row.iter())
                    .map(move |(&x, &y)| (f, x, y))
            }),
        )?
    {
        return Ok(EvidenceLevel::VerinProved);
    }
    let mut claims = Vec::with_capacity(functions.len() * n);
    for (function, row) in functions.iter().zip(&output_rows) {
        for (&variable, &entry) in variables.iter().zip(row.iter()) {
            claims.push(Claim {
                expression: with(ctx, *function, input_guards)?,
                variable,
                order: 1,
                result: with(ctx, entry, output_guards)?,
            });
        }
    }
    let mut roots = vec![matrix, result];
    roots.extend_from_slice(variables);
    check_claims(ctx, &roots, &claims, statement).map(super::sampled_evidence)
}

/// Bound the recursive grid depth on both verification and drop. No
/// partial grid earns evidence; larger problems still get Taylor checks.
fn exact_grid(
    ctx: &Ctx<'_>,
    rows: usize,
    columns: usize,
    entries: impl DoubleEndedIterator<Item = (Expr, Expr, Expr)>,
) -> Result<bool, Error> {
    use crate::core::derivative::{Grid, grid};
    if rows.saturating_mul(columns) > 128 {
        return Ok(false);
    }
    let mut cells = Grid::End;
    for (f, x, y) in entries.rev() {
        let Some(cell) = derivative::partial(ctx, f, x, y)? else {
            return Ok(false);
        };
        cells = Grid::More(Box::new(cell), Box::new(cells));
    }
    match grid(rows, columns, cells, ctx.run()) {
        Ok(v) => Ok(v),
        Err(verin_arithmetic::ArithmeticError::Interrupted(i)) => Err(i.into()),
        Err(_) => Ok(false),
    }
}

/// `value` under `guards`.
fn with(ctx: &Ctx<'_>, value: Expr, guards: &[Expr]) -> Result<Expr, Error> {
    if guards.is_empty() {
        Ok(value)
    } else {
        ctx.guarded(value, guards)
    }
}

/// Every claim at each point: one failing claim refutes; the point holds
/// only when every claim holds there.
fn check_claims(
    ctx: &Ctx<'_>,
    roots: &[Expr],
    claims: &[Claim],
    statement: impl FnOnce() -> Result<Expr, Error>,
) -> Result<EvidenceLevel, Error> {
    for claim in claims {
        if !matches!(
            ctx.view(claim.variable)?,
            NodeView::Symbol(_) | NodeView::Apply { .. }
        ) {
            return Ok(EvidenceLevel::Unsupported);
        }
    }
    let outcome = check_at_points(ctx, roots, |evaluator| {
        let mut combined = Verdict::Holds;
        for claim in claims {
            let verdict = at_point(evaluator, claim)?;
            combined = worse(combined, verdict);
            if matches!(combined, Verdict::Fails) {
                break;
            }
        }
        Ok(combined)
    })?;
    finish(ctx, outcome, roots, statement, "a derivative")
}

/// A symbol, or a call taken as an independent variable: its jet is seeded
/// at its own value, and every other part depends on it only through it.
fn at_point(evaluator: &mut Evaluator<'_, '_>, claim: &Claim) -> Result<Verdict, Error> {
    let variable = claim.variable;
    let real = evaluator
        .ctx
        .facts(claim.variable)?
        .domain
        .standard
        .contains(StandardDomain::REALS);
    let mut taylor = Taylor::new(variable, claim.order, real);
    let expected = taylor.derivative(evaluator, claim.expression)?;
    let verdict = agrees(evaluator, &expected, claim.result)?;
    // The jet leaves out a constant part, which may have no value here.
    if matches!(verdict, Verdict::Fails) && !has_value(evaluator, claim.expression)? {
        return Ok(Verdict::Skip);
    }
    Ok(verdict)
}

/// Whether `e` certainly has a value at the evaluator's point.
fn has_value(evaluator: &mut Evaluator<'_, '_>, e: Expr) -> Result<bool, Error> {
    let ctx = evaluator.ctx;
    let mut value = evaluator.value(e)?;
    if matches!(value, Evaluation::Unknown | Evaluation::Undecided) {
        let bits = ctx.stored_facts(e)?.bits;
        if !bits.contains(FactBits::HAS_PARTIAL | FactBits::HAS_PENDING) {
            return Ok(true);
        }
        let mut boxes = Evaluator::new(ctx, evaluator.point(), Some(BOX_BITS), evaluator.seed);
        value = boxes.value(e)?;
    }
    Ok(value.is_value())
}

/// The combined verdict of two claims at one point.
fn worse(a: Verdict, b: Verdict) -> Verdict {
    let rank = |verdict: &Verdict| match verdict {
        Verdict::Holds => 0,
        Verdict::HoldsApproximately => 1,
        Verdict::Skip => 2,
        Verdict::Undecided => 3,
        Verdict::Fails => 4,
    };
    if rank(&b) > rank(&a) { b } else { a }
}

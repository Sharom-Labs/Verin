//! Factorial hypergeometric folds: a proved shift ratio, a rational
//! telescoping certificate, and separately checked endpoint conditions.

mod creative;

mod gosper;
mod term;
mod wz;

use verin_kernel::{BuiltinFunction as B, Certificate, Ctx, Error, Expr, NodeView, Step, Value};

use super::domain::Domain;

const GOSPER: &str = "gosper_sum";
const WZ: &str = "wz_sum";
const CREATIVE: &str = "creative_telescoping";

/// Quick bounded screen, before expensive domain, ratio or witness work.
pub(super) fn candidate(ctx: &Ctx<'_>, lambda: Expr, domain: Domain<'_>) -> Result<bool, Error> {
    if !matches!(domain, Domain::Range(..) | Domain::Right(_)) {
        return Ok(false);
    }
    let (Some(factorial), NodeView::Lambda { body, .. }) =
        (ctx.registry().function("factorial"), ctx.view(lambda)?)
    else {
        return Ok(false);
    };
    fn scan(
        ctx: &Ctx<'_>,
        e: Expr,
        factorial: verin_kernel::FunctionId,
        fuel: &mut u8,
    ) -> Result<bool, Error> {
        if *fuel == 0 {
            return Ok(false);
        }
        *fuel -= 1;
        Ok(match ctx.view(e)? {
            NodeView::Call { function, .. } if function == factorial => true,
            NodeView::Call {
                function,
                arguments,
            } if function == B::Multiply.id() || function == B::Piecewise.id() => {
                for &part in arguments {
                    if scan(ctx, part, factorial, fuel)? {
                        return Ok(true);
                    }
                    if *fuel == 0 {
                        break;
                    }
                }
                false
            }
            NodeView::Call {
                function,
                arguments: [base, _],
            } if function == B::Power.id() => scan(ctx, *base, factorial, fuel)?,
            _ => false,
        })
    }
    scan(ctx, body, factorial, &mut 32)
}

pub(super) fn sum(
    ctx: &Ctx<'_>,
    body: Expr,
    domain: Domain<'_>,
    args: &[Value],
) -> Result<Option<Expr>, Error> {
    let (a, b) = match domain {
        Domain::Range(a, b) => (a, Some(b)),
        Domain::Right(a) => (a, None),
        _ => return Ok(None),
    };
    let Some(answer) = gosper::sum(ctx, body, a, b, None)? else {
        if let Some(b) = b
            && let Some(answer) = wz::sum(ctx, body, a, b)?
        {
            if ctx.recording() {
                let payload = vec![
                    body,
                    a,
                    b,
                    answer.other,
                    super::int(ctx, answer.shift)?,
                    wz::witness(ctx, answer.shift)?,
                    answer.value,
                ];
                record(ctx, args, WZ, payload, answer.value)?;
            }
            return Ok(Some(answer.value));
        }
        if let Some(b) = b
            && let Some(answer) = creative::sum(ctx, body, a, b)?
        {
            let output = match answer.value {
                Some(value) => value,
                None => super::scoped_sum_from_args(ctx, args, body)?,
            };
            if ctx.recording() {
                let flag = ctx.construct_builtin(
                    if answer.value.is_some() {
                        B::True
                    } else {
                        B::False
                    },
                    &[],
                )?;
                let payload = vec![
                    body,
                    a,
                    b,
                    answer.coefficients,
                    answer.certificate,
                    answer.solution,
                    flag,
                    output,
                ];
                record(ctx, args, CREATIVE, payload, output)?;
            }
            return Ok(Some(output));
        }
        return Ok(None);
    };
    if ctx.recording() {
        // The witness uses a lexical slot, so replay does not depend on
        // the spelling or assumptions of the caller's bound symbol.
        let proof = ctx.lambda(1, answer.witness)?;
        let upper = match b {
            Some(b) => b,
            None => ctx.construct_builtin(B::Infinity, &[])?,
        };
        let payload = vec![body, a, upper, proof, answer.solution, answer.value];
        record(ctx, args, GOSPER, payload, answer.value)?;
    }
    Ok(Some(answer.value))
}

fn record(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    kind: &str,
    payload: Vec<Expr>,
    value: Expr,
) -> Result<(), Error> {
    let (Some(operation), Some(kind)) = (
        ctx.operation(super::SUM),
        ctx.registry().certificate_kind(kind),
    ) else {
        return Ok(());
    };
    let claim = ctx.claim_call(B::Tuple, &payload)?;
    ctx.record(|| Step {
        operation,
        inputs: inputs.to_vec(),
        output: Value::Expr(value),
        rule: None,
        certificate: Some(Certificate {
            kind,
            claim,
            payload,
            cites: Vec::new(),
        }),
    });
    Ok(())
}

/// Replay a recorded rational telescoper without running the witness search.
pub fn replay(ctx: &Ctx<'_>, kind: &str, payload: &[Expr]) -> Result<bool, Error> {
    match (kind, payload) {
        (GOSPER, [body, a, b, witness, solution, result]) => {
            let end = if matches!(ctx.view(*b)?, NodeView::Call { function, arguments: [] } if function==B::Infinity.id())
            {
                None
            } else {
                Some(*b)
            };
            let Some(answer) = gosper::sum(ctx, *body, *a, end, Some(*solution))? else {
                return Ok(false);
            };
            Ok(ctx.lambda(1, answer.witness)? == *witness && answer.value == *result)
        }
        (
            CREATIVE,
            [
                body,
                a,
                b,
                coefficients,
                certificate,
                solution,
                flag,
                output,
            ],
        ) => {
            let closed = if *flag == ctx.construct_builtin(B::True, &[])? {
                true
            } else if *flag == ctx.construct_builtin(B::False, &[])? {
                let plain = super::binder::names(ctx, *output)?.map_or(*output, |(plain, _)| plain);
                let NodeView::Call {
                    function,
                    arguments: [original, bounds, ..],
                } = ctx.view(plain)?
                else {
                    return Ok(false);
                };
                if ctx.registry().function(super::SUM) != Some(function)
                    || original != body
                    || super::tuple(ctx, *bounds)? != Some(&[*a, *b])
                {
                    return Ok(false);
                }
                false
            } else {
                return Ok(false);
            };
            creative::replay(
                ctx,
                *body,
                *a,
                *b,
                &creative::Answer {
                    coefficients: *coefficients,
                    certificate: *certificate,
                    solution: *solution,
                    value: closed.then_some(*output),
                },
            )
        }
        (WZ, [body, a, b, other, shift, witness, result]) => {
            let Some(answer) = wz::sum(ctx, *body, *a, *b)? else {
                return Ok(false);
            };
            Ok(answer.other == *other
                && answer.value == *result
                && super::int(ctx, answer.shift)? == *shift
                && wz::witness(ctx, answer.shift)? == *witness
                && wz::verify_identity(ctx, answer.shift)?)
        }
        _ => Ok(false),
    }
}

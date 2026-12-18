//! The `simplify` operation: arguments, the engine, and recording.

use verin_kernel::{Ctx, Error, Value};

use crate::engine::simplify_impl;
use crate::invalid;
use crate::options::Options;

/// `simplify(expression, method, method_exclude, strategy, budget, cost)`; the
/// options may be left off from the end.
pub(crate) fn simplify_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let Some((Value::Expr(expression), rest)) = arguments.split_first() else {
        return Err(invalid("expression", "simplify takes one expression"));
    };
    let options = Options::from_arguments(ctx, rest)?;
    let (result, report) = simplify_impl(ctx, *expression, &options, true, false)?;
    if ctx.recording() && result != *expression {
        crate::report::record(ctx, arguments, *expression, result, &report.steps)?;
    }
    Ok(Value::Expr(result))
}

/// Absent or exact work-unit stops are deterministic. Duration and combined
/// budgets skip the result cache, even when the same call finished before.
pub(crate) fn deterministic(_: &Ctx<'_>, arguments: &[Value]) -> bool {
    matches!(
        arguments.get(4),
        None | Some(Value::Nothing | Value::Integer(_))
    ) && !matches!(arguments.get(5), Some(Value::CostFunction(_)))
}

/// The report is kept out of the result cache: elapsed time is an observation
/// of this call, not a mathematical property of its result.
pub(crate) fn report_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    use crate::measure::Measure;
    use verin_kernel::{ErrorKind, EvidenceLevel as E, Report, ReportEvidence, ReportStep};

    let started = ctx.run().clock().elapsed();
    let [Value::Expr(expression), rest @ ..] = arguments else {
        return Err(invalid(
            "expression",
            "simplify.report takes one expression",
        ));
    };
    let (options, minimum) = if let Some(minimum) = rest.get(5) {
        (&rest[..5], minimum)
    } else {
        (rest, &Value::Nothing)
    };
    if rest.len() > 6 {
        return Err(invalid(
            "expression",
            "too many arguments to simplify.report",
        ));
    }
    let minimum = match minimum {
        Value::Nothing => None,
        Value::Text(choice) => Some(match choice.as_str() {
            "proved" | "checked" => E::VerinProved,
            "inconclusive" => E::Inconclusive,
            "unsupported" => E::Unsupported,
            _ => {
                return Err(invalid(
                    "minimum_evidence",
                    "choose proved, checked, inconclusive, or unsupported",
                ));
            }
        }),
        _ => {
            return Err(invalid(
                "minimum_evidence",
                "choose an evidence level by name",
            ));
        }
    };
    let options = Options::from_arguments(ctx, options)?;
    let (result, report) = simplify_impl(ctx, *expression, &options, false, true)?;
    let operation = ctx.operation("simplify");
    let empty = &[][..];
    let checkers = operation.map_or(empty, |operation| ctx.registry().checkers(operation));
    let evidence = |before, after, require| -> Result<Option<ReportEvidence>, Error> {
        let Some(minimum) = minimum else {
            return Ok(None);
        };
        let start = ctx.run().clock().elapsed();
        let mut level = E::Unsupported;
        for checker in checkers {
            let verdict = checker(ctx, &[Value::Expr(before)], &Value::Expr(after))?;
            if verdict == E::Failed {
                level = verdict;
                break;
            }
            level = level.min(verdict);
        }
        if level == E::Failed || (require && level > minimum) {
            return Err(Error::new(
                ErrorKind::InsufficientEvidence,
                format!("simplify.report reached {level:?}, below {minimum:?}"),
            ));
        }
        let (name, method) = match level {
            E::VerinProved | E::LeanCertified => ("proved", "exact"),
            E::NumericallyChecked => ("inconclusive", "sampled"),
            E::Inconclusive => ("inconclusive", "inconclusive"),
            E::Unsupported | E::Failed => ("unsupported", "unsupported"),
        };
        Ok(Some(ReportEvidence {
            level: name.to_owned(),
            scope: "equivalence on the same domain of definition".to_owned(),
            method: method.to_owned(),
            elapsed: ctx.run().clock().elapsed().saturating_sub(start),
        }))
    };
    let proof = if minimum.is_some() {
        evidence(ctx.force(*expression)?, result, true)?
    } else {
        None
    };
    let mut measure = Measure::new(ctx);
    measure.set_weights(&options.weights);
    measure.set_callback(options.cost_function);
    let steps = report
        .steps
        .into_iter()
        .map(|step| {
            Ok(ReportStep {
                method: step.method.to_owned(),
                rule: step
                    .theorems
                    .first()
                    .map_or(step.method, |cite| &cite.0)
                    .to_owned(),
                before: step.subject,
                after: Some(step.output),
                size_before: measure.size(ctx, step.subject)?,
                size_after: measure.size(ctx, step.output)?,
                elapsed: step.elapsed,
                accepted: true,
                conditions: step.conditions,
                evidence: evidence(step.subject, step.output, false)?,
            })
        })
        .collect::<Result<_, Error>>()?;
    Ok(Report {
        result,
        steps,
        elapsed: ctx.run().clock().elapsed().saturating_sub(started),
        budget_exhausted: report.budget_exhausted,
        evidence: proof,
    }
    .into_value())
}

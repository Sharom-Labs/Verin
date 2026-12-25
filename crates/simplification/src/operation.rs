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
    // With default options an inert leaf has neither guards to refine
    // nor children to rewrite. Explicit strategies, custom rules and
    // malformed option lists must still go through option validation.
    if rest.len() <= 7
        && rest
            .iter()
            .enumerate()
            .all(|(i, v)| matches!(v, Value::Nothing) || i == 6 && matches!(v, Value::Bool(false)))
        && matches!(
            ctx.node_kind(*expression)?,
            verin_kernel::NodeKind::Integer
                | verin_kernel::NodeKind::Rational
                | verin_kernel::NodeKind::Symbol
                | verin_kernel::NodeKind::Function
                | verin_kernel::NodeKind::Slot
        )
    {
        ctx.check()?;
        return Ok(Value::Expr(*expression));
    }
    let options = Options::from_arguments(ctx, rest)?;
    let (result, report) = simplify_impl(ctx, *expression, &options, Some(arguments), false)?;
    if ctx.recording() && result != *expression && report.assumed.is_empty() {
        // A checked custom callback is not itself part of the proof. Keep
        // host callbacks out of the recorded arguments and replay the
        // checked expression steps instead.
        let mut replayable;
        let inputs = if options.custom.is_empty() {
            arguments
        } else {
            replayable = arguments.to_vec();
            replayable[6] = Value::Nothing;
            &replayable
        };
        crate::report::record(ctx, inputs, *expression, result, &report.steps)?;
    }
    let result = match report.limit {
        Some(limit) => {
            use verin_incomplete::Reason;
            use verin_kernel::IncompleteLimit;
            let reason = match limit {
                IncompleteLimit::Time => Reason::Time,
                IncompleteLimit::Memory => Reason::Memory,
                IncompleteLimit::Branches => Reason::Branches,
            };
            verin_incomplete::simplify(ctx, reason, result, arguments)?
        }
        None => result,
    };
    Ok(Value::Expr(result))
}

/// Time and memory stops depend on the current run, so skip the cache.
pub(crate) fn deterministic(_: &Ctx<'_>, arguments: &[Value]) -> bool {
    matches!(arguments.get(4), None | Some(Value::Nothing))
        && !matches!(arguments.get(5), Some(Value::CostFunction(_)))
        && matches!(arguments.get(6), None | Some(Value::Nothing))
}

/// The report is kept out of the result cache: elapsed time is an observation
/// of this call, not a mathematical property of its result.
pub(crate) fn report_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    use verin_kernel::{ErrorKind, EvidenceLevel as E, Report, ReportEvidence};

    let started = ctx.run().clock().elapsed();
    let [Value::Expr(expression), rest @ ..] = arguments else {
        return Err(invalid(
            "expression",
            "simplify.report takes one expression",
        ));
    };
    if rest.len() > 8 {
        return Err(invalid(
            "expression",
            "too many arguments to simplify.report",
        ));
    }
    let minimum = rest.get(5).unwrap_or(&Value::Nothing);
    let options: Vec<_> = rest
        .iter()
        .take(5)
        .chain(rest.iter().skip(6))
        .cloned()
        .collect();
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
    let options = Options::from_arguments(ctx, &options)?;
    let (result, report) = simplify_impl(ctx, *expression, &options, None, true)?;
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
    use crate::report::assumption;
    let proof = if report.assumed.is_empty() {
        if minimum.is_some() {
            evidence(ctx.force(*expression)?, result, true)?
        } else {
            None
        }
    } else {
        if minimum.is_some_and(|level| level < E::Inconclusive) {
            return Err(Error::new(
                ErrorKind::InsufficientEvidence,
                format!("simplify.report assumes {}", report.assumed.join(", ")),
            ));
        }
        Some(assumption(&report.assumed.join(", ")))
    };
    let mut steps = report.trace;
    if minimum.is_some() {
        for step in &mut steps {
            if let Some(after) = step.after
                && step.evidence.is_none()
            {
                step.evidence = evidence(step.before, after, false)?;
            }
        }
    }
    Ok(Report {
        result,
        steps,
        elapsed: ctx.run().clock().elapsed().saturating_sub(started),
        budget_exhausted: report.budget_exhausted,
        evidence: proof,
    }
    .into_value())
}

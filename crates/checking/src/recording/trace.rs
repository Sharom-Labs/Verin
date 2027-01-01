//! Finding the steps behind a result, by search.

use verin_kernel::{
    BuiltinFunction, Certificate, ConstructionStep, Ctx, Error, ErrorKind, EvidenceLevel, Expr,
    IdSet, NodeView, Step, Value,
};

use super::{RecordedStep, Recording};
use crate::certificate::{claim, rewrite_chain};
use crate::checkers::check_certificate;

/// Adds `e` and everything below it to `found`.
pub(crate) fn add_subterms(ctx: &Ctx<'_>, e: Expr, found: &mut IdSet<Expr>) -> Result<(), Error> {
    let mut pending = vec![e];
    while let Some(e) = pending.pop() {
        if !found.insert(e) {
            continue;
        }
        ctx.check()?;
        match ctx.view(e)? {
            NodeView::Call { arguments, .. } => pending.extend_from_slice(arguments),
            NodeView::Apply { head, arguments } => {
                pending.push(head);
                pending.extend_from_slice(arguments);
            }
            NodeView::Guarded { value, conditions } => {
                pending.push(value);
                pending.extend_from_slice(conditions);
            }
            NodeView::Lambda { body, .. } => pending.push(body),
            _ => {}
        }
    }
    Ok(())
}

fn add_value(ctx: &Ctx<'_>, value: &Value, found: &mut IdSet<Expr>) -> Result<(), Error> {
    match value {
        Value::Expr(e) => add_subterms(ctx, *e, found),
        Value::List(items) => items
            .iter()
            .try_for_each(|item| add_value(ctx, item, found)),
        _ => Ok(()),
    }
}

fn mentions(value: &Value, found: &IdSet<Expr>) -> bool {
    match value {
        Value::Expr(e) => found.contains(e),
        Value::List(items) => items.iter().any(|item| mentions(item, found)),
        _ => false,
    }
}

/// An operation's diagnostic tuple must contain the actual result in
/// its designated output position, not merely mention it as an input or
/// intermediate. The kind's checker independently binds this tuple to its proof.
fn certificate_binds_result(
    ctx: &Ctx<'_>,
    operation: &str,
    certificate: &Certificate,
    inputs: &[Value],
    output: &Value,
) -> Result<bool, Error> {
    let Some(kind) = ctx.registry().certificate_kind_descriptor(certificate.kind) else {
        return Ok(false);
    };
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(certificate.claim)?
    else {
        return Ok(false);
    };
    if function != BuiltinFunction::Tuple.id() {
        return Ok(false);
    }
    if kind.name == "root_isolation" {
        let &[_, selection, _, _, .., input, variable] = arguments else {
            return Ok(false);
        };
        let [
            Value::Expr(actual_input),
            Value::Expr(actual_variable),
            rest @ ..,
        ] = inputs
        else {
            return Ok(false);
        };
        let selected = match (operation, rest, ctx.view(selection)?) {
            ("root_of", [Value::Integer(index)], NodeView::Integer(n)) => n == index,
            ("real_roots", [], NodeView::Integer(n)) => n.to_i64() == Some(-2),
            ("all_roots", [], NodeView::Integer(n)) => n.to_i64() == Some(-1),
            _ => false,
        };
        if input != *actual_input || variable != *actual_variable || !selected {
            return Ok(false);
        }
    }
    if matches!(
        (operation, kind.name.as_str()),
        ("sum", "gosper_sum" | "wz_sum" | "creative_telescoping")
    ) {
        let &[body, lower, upper, .., result] = arguments else {
            return Ok(false);
        };
        return Ok(output == &Value::Expr(result)
            && verin_discrete::sum_certificate_matches(ctx, inputs, body, lower, upper)?);
    }
    let index = match (operation, kind.name.as_str()) {
        ("gcd", "gcd_cofactors")
        | ("discriminant", "discriminant")
        | ("integrate", "antiderivative" | "not_elementary")
        | ("solve", "solution_set")
        | ("minimal_polynomial" | "to_root", "algebraic_value")
        | ("jacobian", "jacobian")
        | ("characteristic_polynomial", "characteristic_polynomial")
        | ("matrix_power", "matrix_power")
        | ("linear_solve", "linear_solution")
        | ("degree", "degree")
        | ("groebner_basis", "groebner_basis")
        | ("is_zero_dimensional", "zero_dimensional")
        | ("all_roots" | "real_roots", "root_isolation") => 2,
        ("resultant", "resultant")
        | ("pseudo_remainder", "pseudo_division")
        | ("reduce", "polynomial_reduction")
        | ("derivative", "derivative")
        | ("cofactor", "cofactor")
        | ("subresultants", "subresultant_sequence") => 3,
        ("limit", "limit") | ("is_in_ideal", "ideal_membership") => 4,
        ("series_expansion", "series_expansion") => 5,
        ("determinant", "determinant")
        | ("inverse", "inverse")
        | ("row_reduce", "row_reduction")
        | ("echelon_form", "echelon_form")
        | ("adjugate", "adjugate")
        | ("cofactor_matrix", "cofactor_matrix")
        | ("is_nilpotent", "is_nilpotent") => 1,
        ("root_of", "root_isolation") => {
            let (Some(&roots), Value::Expr(result)) = (arguments.get(2), output) else {
                return Ok(false);
            };
            return Ok(
                matches!(ctx.view(roots)?, NodeView::Call { function, arguments: &[root] }
                if function == BuiltinFunction::Tuple.id() && root == *result),
            );
        }
        _ => return Ok(false),
    };
    let Some(&field) = arguments.get(index) else {
        return Ok(false);
    };
    if !matches_field(ctx, field, output)? {
        return Ok(false);
    }
    // The selection and the trailing problem fields were checked above.
    if kind.name == "root_isolation" {
        return Ok(true);
    }
    inputs_match(
        ctx,
        operation,
        inputs,
        &arguments[..index],
        &certificate.payload,
    )
}

/// Most diagnostic tuples start with the call's mathematical inputs.
/// Account explicitly for option encodings, implicit defaults, and witnesses
/// that are not inputs. Never accept an unmatched prefix or extra arguments.
fn inputs_match(
    ctx: &Ctx<'_>,
    operation: &str,
    inputs: &[Value],
    fields: &[Expr],
    payload: &[Expr],
) -> Result<bool, Error> {
    let number = |e: Expr, expected: i64| -> Result<bool, Error> {
        Ok(matches!(ctx.view(e)?, NodeView::Integer(n) if n.to_i64() == Some(expected)))
    };
    let prefix = match (operation, inputs) {
        ("integrate", [_, _, Value::Text(_)] | [_, _, Value::Text(_), Value::Nothing]) => 2,
        (
            "solve",
            [
                _,
                Value::List(_),
                Value::Text(_) | Value::List(_) | Value::Nothing,
            ],
        ) => 2,
        (
            "solve",
            [
                _,
                Value::List(_),
                _,
                Value::Nothing,
                Value::Nothing,
                Value::Nothing,
                Value::Nothing,
                Value::Nothing,
                _,
            ],
        ) => 2,
        ("to_root", [_]) if number(fields[1], 0)? => 1,
        ("limit", [_, _, _, Value::Text(side)])
        | ("series_expansion", [_, _, _, _, Value::Text(side)]) => {
            let code = match side.as_str() {
                "left" => -1,
                "both" => 0,
                "right" => 1,
                _ => return Ok(false),
            };
            if !number(fields[fields.len() - 1], code)? {
                return Ok(false);
            }
            fields.len() - 1
        }
        ("groebner_basis", [_, _, Value::Text(order), modulus])
        | ("reduce", [_, _, _, Value::Text(order), modulus]) => {
            let Some([order_field, modulus_field, ..]) = payload.get(fields.len()..) else {
                return Ok(false);
            };
            let code = match order.as_str() {
                "lexicographic" => 0,
                "graded_lexicographic" => 1,
                "graded_reverse_lexicographic" => 2,
                _ => return Ok(false),
            };
            let same_modulus = match modulus {
                Value::Nothing => number(*modulus_field, 0)?,
                Value::Integer(n) if n.to_i64().is_some_and(|n| n > 1) => {
                    matches_field(ctx, *modulus_field, modulus)?
                }
                _ => false,
            };
            if !number(*order_field, code)? || !same_modulus {
                return Ok(false);
            }
            fields.len()
        }
        ("is_in_ideal", [_, _, _, Value::Nothing]) => 3, // field 3 is the remainder
        ("is_zero_dimensional", [_, _, Value::Nothing]) => 2,
        (
            "integrate"
            | "solve"
            | "to_root"
            | "limit"
            | "series_expansion"
            | "groebner_basis"
            | "reduce"
            | "is_in_ideal"
            | "is_zero_dimensional",
            _,
        ) => return Ok(false),
        _ if fields.len() == inputs.len() => fields.len(),
        _ => return Ok(false),
    };
    for (i, (&field, input)) in fields[..prefix].iter().zip(inputs).enumerate() {
        let same = match (operation, i, input) {
            ("series_expansion", 2, Value::Nothing) => number(field, 0)?,
            ("derivative", 2, Value::Integer(_))
            | ("matrix_power", 1, Value::Integer(_))
            | ("cofactor", 1 | 2, Value::Integer(_)) => matches_field(ctx, field, input)?,
            ("solve" | "degree" | "jacobian", 1, Value::List(_))
            | ("groebner_basis" | "is_zero_dimensional", 0 | 1, Value::List(_))
            | ("reduce" | "is_in_ideal", 1 | 2, Value::List(_)) => {
                matches_field(ctx, field, input)?
            }
            (_, _, Value::Expr(actual)) => field == *actual,
            _ => false,
        };
        if !same {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Compare a diagnostic field with the returned value without constructing
/// a new expression from it (in particular without moving its guards).
fn matches_field(ctx: &Ctx<'_>, expression: Expr, output: &Value) -> Result<bool, Error> {
    if let Value::Expr(result) = output {
        return Ok(expression == *result);
    }
    Ok(match (ctx.view(expression)?, output) {
        (NodeView::Integer(claimed), Value::Integer(actual)) => claimed == actual,
        (
            NodeView::Call {
                function,
                arguments: &[],
            },
            Value::Bool(value),
        ) => {
            function
                == if *value {
                    BuiltinFunction::True
                } else {
                    BuiltinFunction::False
                }
                .id()
        }
        (
            NodeView::Call {
                function,
                arguments,
            },
            Value::List(items),
        ) if function == BuiltinFunction::Tuple.id() && arguments.len() == items.len() => {
            for (&expression, value) in arguments.iter().zip(items) {
                if !matches_field(ctx, expression, value)? {
                    return Ok(false);
                }
            }
            true
        }
        _ => false,
    })
}

/// Checks a recorded operation only when its certificate is about the value
/// it actually returned, not about an internal witness or a different output.
pub fn check_operation_step(ctx: &Ctx<'_>, step: &Step) -> Result<EvidenceLevel, Error> {
    let Some(certificate) = &step.certificate else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let name = ctx.registry().operation_name(step.operation);
    let bound = match claim(ctx, name, &step.inputs, &step.output) {
        Ok(expected) => expected == certificate.claim,
        Err(_) => certificate_binds_result(ctx, name, certificate, &step.inputs, &step.output)?,
    };
    if !bound {
        return Ok(EvidenceLevel::Unsupported);
    }
    check_certificate(ctx, certificate)
}

impl Recording {
    /// The steps that built `result`, in recorded order, found by search
    /// backward from it: a step belongs if its output is part of `result`
    /// or of an input of a step that belongs.
    pub fn trace(&self, ctx: &Ctx<'_>, result: Expr) -> Result<Vec<RecordedStep>, Error> {
        ctx.check_handle(result)?;
        ctx.check()?;
        let steps = self.steps();
        trace_before(ctx, &steps, steps.len(), result)
    }

    /// The certificate for the last non-reflexive operation call that returned
    /// `result`: the call's own certificate when it states its result (an
    /// expansion, a factorization, gcd cofactors), otherwise a
    /// `rewrite_chain` certificate of its claim and the construction steps
    /// in the call's trace.
    pub fn certificate(&self, ctx: &Ctx<'_>, result: Expr) -> Result<Certificate, Error> {
        ctx.check_handle(result)?;
        ctx.check()?;
        let steps = self.steps();
        let output = Value::Expr(result);
        let Some((index, call)) =
            steps
                .iter()
                .enumerate()
                .rev()
                .find_map(|(index, step)| match step {
                    RecordedStep::Operation(call) if call.output == output => {
                        let name = ctx.registry().operation_name(call.operation);
                        // An unchanged rewrite proves nothing about the operation
                        // that originally produced this value.
                        let no_op = call.inputs.first() == Some(&output)
                            && matches!(
                                name,
                                "expand"
                                    | "cancel"
                                    | "together"
                                    | "apart"
                                    | "factor"
                                    | "simplify"
                                    | "replace_matching"
                            );
                        (!no_op).then_some((index, call))
                    }
                    _ => None,
                })
        else {
            return Err(Error::new(
                ErrorKind::InvalidArgument {
                    parameter: "result".into(),
                },
                "no recorded operation call produced this value; was recording on?",
            ));
        };
        // The operation records its own certificate as a step of the same
        // call, just before the dispatcher records the call.
        let own = steps[..=index].iter().rev().find_map(|step| match step {
            RecordedStep::Operation(step)
                if step.operation == call.operation
                    && step.inputs == call.inputs
                    && step.output == call.output =>
            {
                step.certificate.as_ref()
            }
            _ => None,
        });
        let operation = ctx.registry().operation_name(call.operation);
        let rewrite = claim(ctx, operation, &call.inputs, &call.output);
        if let Some(certificate) = own {
            if let Ok(expected) = rewrite {
                if certificate.claim == expected {
                    return Ok(certificate.clone());
                }
            } else if certificate_binds_result(ctx, operation, certificate, &call.inputs, &output)?
            {
                return Ok(certificate.clone());
            }
        }
        let claim = rewrite.map_err(|error| match error.kind {
            ErrorKind::InvalidArgument { ref parameter } if parameter == "operation" => Error::new(
                ErrorKind::InsufficientEvidence,
                format!("certification is unsupported for this call of '{operation}'"),
            ),
            _ => error,
        })?;
        let constructions: Vec<ConstructionStep> = trace_before(ctx, &steps, index, result)?
            .into_iter()
            .filter_map(|step| match step {
                RecordedStep::Construction(step) => Some(step),
                RecordedStep::Operation(_) => None,
            })
            .collect();
        rewrite_chain(ctx, claim, &constructions)
    }

    /// The certificate for `result` (see [`certificate`](Self::certificate))
    /// and the evidence level its check reached.
    ///
    /// When the settings ask for `minimum_evidence` `lean_certified`, the
    /// claim is also checked by Lean in the project named by
    /// `VERIN_LEAN_PROJECT` (raising `InsufficientEvidence` with
    /// instructions when it is not set), with verdicts cached where Verin's
    /// disk cache lives. Otherwise Lean is never involved.
    pub fn certify(
        &self,
        ctx: &Ctx<'_>,
        result: Expr,
    ) -> Result<(Certificate, EvidenceLevel), Error> {
        let certificate = self.certificate(ctx, result)?;
        let required = ctx.settings().minimum_evidence;
        let (level, why) = if required == Some(EvidenceLevel::LeanCertified) {
            certify_with_lean(ctx, &certificate)?
        } else {
            (check_certificate(ctx, &certificate)?, None)
        };
        if let Some(required) = required
            && level > required
        {
            return Err(Error::new(
                ErrorKind::InsufficientEvidence,
                format!(
                    "reached {level:?}, need {required:?}{}; choose a weaker minimum or another method",
                    why.map_or(String::new(), |why| format!(" ({why})"))
                ),
            ));
        }
        Ok((certificate, level))
    }
}

/// The level of `certificate` with Lean replay in the environment's project,
/// and why it is not `lean_certified`.
fn certify_with_lean(
    ctx: &Ctx<'_>,
    certificate: &Certificate,
) -> Result<(EvidenceLevel, Option<String>), Error> {
    let missing = |why: String| {
        Error::new(
            ErrorKind::InsufficientEvidence,
            format!(
                "lean_certified needs Lean: {why}. Build Verin's Lean project (`lake build` in its \
                 `lean/` folder) and set {} to that folder",
                verin_lean::PROJECT_VARIABLE
            ),
        )
    };
    let project = verin_lean::LeanProject::from_environment()
        .map_err(|error| missing(error.0))?
        .ok_or_else(|| missing(format!("{} is not set", verin_lean::PROJECT_VARIABLE)))?;
    let cache = verin_lean::VerdictCache::from_environment();
    let mut certification = crate::lean::lean_certify(
        ctx,
        std::slice::from_ref(certificate),
        &project,
        cache.as_ref(),
    )?;
    // Lean's own messages can be long; what it proved instead is not.
    let why = certification.reasons[0].take().map(|why| {
        let first = why.lines().next().unwrap_or_default().to_string();
        if first.len() < why.len() {
            first + " ..."
        } else {
            first
        }
    });
    Ok((certification.levels[0], why))
}

/// The trace of `result` among `steps[..end]`.
fn trace_before(
    ctx: &Ctx<'_>,
    steps: &[RecordedStep],
    end: usize,
    result: Expr,
) -> Result<Vec<RecordedStep>, Error> {
    let mut wanted = IdSet::default();
    add_subterms(ctx, result, &mut wanted)?;
    let mut found = Vec::new();
    for step in steps[..end].iter().rev() {
        ctx.check()?;
        match step {
            RecordedStep::Construction(construction) if wanted.contains(&construction.output) => {
                for &argument in &construction.arguments {
                    add_subterms(ctx, argument, &mut wanted)?;
                }
                found.push(step.clone());
            }
            RecordedStep::Operation(call) if mentions(&call.output, &wanted) => {
                for input in &call.inputs {
                    add_value(ctx, input, &mut wanted)?;
                }
                found.push(step.clone());
            }
            _ => {}
        }
    }
    found.reverse();
    Ok(found)
}

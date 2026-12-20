//! What a call did: its steps, whether the budget ran out, and the
//! `rewrite_chain` certificate recorded while recording is on.

use verin_kernel::{
    BuiltinFunction, Certificate, Ctx, Error, Expr, IncompleteLimit, Integer, NodeView,
    RuleTheorem, Step, Value,
};

/// One accepted rewrite: `method` turned the part `subject` into `output`
/// (each occurrence), citing `theorems`, under `conditions` the facts
/// proved.
#[derive(Clone, Debug, PartialEq)]
pub struct SimplifyStep {
    pub method: std::borrow::Cow<'static, str>,
    pub subject: Expr,
    pub output: Expr,
    pub theorems: Vec<RuleTheorem>,
    pub conditions: Vec<Expr>,
    pub elapsed: std::time::Duration,
}

/// The report of one call.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Report {
    /// Accepted steps, in order. Replaying them from the input (each
    /// subject replaced by its output, parents rebuilt by construction)
    /// gives the result.
    pub steps: Vec<SimplifyStep>,
    /// Candidate diagnostics, collected only for the declared report operation.
    pub(crate) assumed: Vec<String>,
    pub(crate) trace: Vec<verin_kernel::ReportStep>,
    /// Whether the budget ran out (the result is then the smallest form
    /// found so far).
    pub budget_exhausted: bool,
    pub(crate) limit: Option<IncompleteLimit>,
    pub elapsed: std::time::Duration,
}

impl Report {
    pub(crate) fn stop(&mut self, limit: IncompleteLimit) {
        self.limit = Some(limit);
        self.budget_exhausted = true;
    }
}

pub(crate) fn assumption(methods: &str) -> verin_kernel::ReportEvidence {
    verin_kernel::ReportEvidence {
        level: "inconclusive".to_owned(),
        scope: "equivalence conditional on the custom methods".to_owned(),
        method: format!("assumes {methods}"),
        elapsed: std::time::Duration::ZERO,
    }
}

/// Records the call's `rewrite_chain` certificate (kind and payload owned
/// by `verin-checking`; payload format version 2: one
/// `tuple(function, tuple(arguments), output, tuple(conditions),
/// tuple(theorem indices))` per step, after `tuple(input, result, input guards, result guards)`).
pub(crate) fn record(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    expression: Expr,
    result: Expr,
    steps: &[SimplifyStep],
) -> Result<(), Error> {
    let (Some(operation), Some(kind)) = (
        ctx.operation("simplify"),
        ctx.registry().certificate_kind("rewrite_chain"),
    ) else {
        return Ok(());
    };
    let mut cites: Vec<RuleTheorem> = steps
        .iter()
        .flat_map(|step| step.theorems.iter().cloned())
        .collect();
    cites.sort();
    cites.dedup();
    let tuple = |items: &[Expr]| ctx.claim_call(BuiltinFunction::Tuple, items);
    let mut payload = Vec::with_capacity(steps.len() + 1);
    // Keep the versioned identity header's separate guard lists.
    let split = |expr| -> Result<_, Error> {
        match ctx.view(expr)? {
            NodeView::Guarded { value, conditions } => Ok((value, tuple(conditions)?)),
            _ => Ok((expr, tuple(&[])?)),
        }
    };
    let (left, left_guards) = split(expression)?;
    let (right, right_guards) = split(result)?;
    payload.push(tuple(&[left, right, left_guards, right_guards])?);
    for step in steps {
        let mut conditions = step.conditions.clone();
        let subject = match ctx.view(step.subject)? {
            NodeView::Guarded {
                value,
                conditions: input,
            } => {
                conditions.extend_from_slice(input);
                value
            }
            _ => step.subject,
        };
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(subject)?
        else {
            continue;
        };
        let mut indices = Vec::with_capacity(step.theorems.len());
        for theorem in &step.theorems {
            let index = cites.binary_search(theorem).unwrap_or_default();
            indices.push(ctx.integer(Integer::from_i64(index as i64))?);
        }
        payload.push(tuple(&[
            ctx.function_value(function)?,
            tuple(arguments)?,
            step.output,
            tuple(&conditions)?,
            tuple(&indices)?,
        ])?);
    }
    let claim = ctx.claim_call(BuiltinFunction::Equal, &[expression, result])?;
    ctx.record(|| Step {
        operation,
        inputs: inputs.to_vec(),
        output: Value::Expr(result),
        rule: None,
        certificate: Some(Certificate {
            kind,
            claim,
            payload,
            cites,
        }),
    });
    Ok(())
}

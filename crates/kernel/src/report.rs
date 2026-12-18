//! Typed view of the report record that crosses the operation table.

use std::time::Duration;

use crate::{Error, ErrorKind, Expr, Integer, Value};

/// The diagnostic trace and result of an operation.
#[derive(Clone, Debug, PartialEq)]
pub struct Report {
    pub result: Expr,
    pub steps: Vec<ReportStep>,
    pub elapsed: Duration,
    pub budget_exhausted: bool,
    pub evidence: Option<ReportEvidence>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ReportStep {
    pub method: String,
    pub rule: String,
    pub before: Expr,
    pub after: Option<Expr>,
    pub size_before: u64,
    pub size_after: u64,
    pub elapsed: Duration,
    pub accepted: bool,
    pub conditions: Vec<Expr>,
    pub evidence: Option<ReportEvidence>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ReportEvidence {
    pub level: String,
    pub scope: String,
    pub method: String,
    pub elapsed: Duration,
}

impl Report {
    /// A report crosses generic adapters as `[result, steps, nanoseconds,
    /// budget_exhausted, evidence]`. A step has method, rule, before,
    /// optional after, sizes, nanoseconds, accepted, conditions and evidence.
    #[doc(hidden)]
    pub fn into_value(self) -> Value {
        let count = |n| Value::Integer(Integer::from_u64(n));
        let duration = |d: Duration| count(u64::try_from(d.as_nanos()).unwrap_or(u64::MAX));
        let evidence = |e: Option<ReportEvidence>| {
            e.map_or(Value::Nothing, |e| {
                Value::List(vec![
                    Value::Text(e.level),
                    Value::Text(e.scope),
                    Value::Text(e.method),
                    duration(e.elapsed),
                ])
            })
        };
        let steps = self
            .steps
            .into_iter()
            .map(|s| {
                Value::List(vec![
                    Value::Text(s.method),
                    Value::Text(s.rule),
                    Value::Expr(s.before),
                    s.after.map_or(Value::Nothing, Value::Expr),
                    count(s.size_before),
                    count(s.size_after),
                    duration(s.elapsed),
                    Value::Bool(s.accepted),
                    Value::List(s.conditions.into_iter().map(Value::Expr).collect()),
                    evidence(s.evidence),
                ])
            })
            .collect();
        Value::List(vec![
            Value::Expr(self.result),
            Value::List(steps),
            duration(self.elapsed),
            Value::Bool(self.budget_exhausted),
            evidence(self.evidence),
        ])
    }

    #[doc(hidden)]
    pub fn from_value(operation: &str, value: Value) -> Result<Self, Error> {
        fn integer(n: &Integer) -> Option<u64> {
            u64::try_from(n.to_i128()?).ok()
        }
        fn evidence(value: &Value) -> Option<Option<ReportEvidence>> {
            if *value == Value::Nothing {
                return Some(None);
            }
            let Value::List(fields) = value else {
                return None;
            };
            let [
                Value::Text(level),
                Value::Text(scope),
                Value::Text(method),
                Value::Integer(nanos),
            ] = fields.as_slice()
            else {
                return None;
            };
            Some(Some(ReportEvidence {
                level: level.clone(),
                scope: scope.clone(),
                method: method.clone(),
                elapsed: Duration::from_nanos(integer(nanos)?),
            }))
        }
        fn step(value: &Value) -> Option<ReportStep> {
            let Value::List(fields) = value else {
                return None;
            };
            let [
                Value::Text(method),
                Value::Text(rule),
                Value::Expr(before),
                after,
                Value::Integer(size_before),
                Value::Integer(size_after),
                Value::Integer(nanos),
                Value::Bool(accepted),
                Value::List(conditions),
                proof,
            ] = fields.as_slice()
            else {
                return None;
            };
            let after = match after {
                Value::Expr(e) => Some(*e),
                Value::Nothing => None,
                _ => return None,
            };
            let conditions = conditions
                .iter()
                .map(|value| match value {
                    Value::Expr(e) => Some(*e),
                    _ => None,
                })
                .collect::<Option<_>>()?;
            Some(ReportStep {
                method: method.clone(),
                rule: rule.clone(),
                before: *before,
                after,
                size_before: integer(size_before)?,
                size_after: integer(size_after)?,
                elapsed: Duration::from_nanos(integer(nanos)?),
                accepted: *accepted,
                conditions,
                evidence: evidence(proof)?,
            })
        }
        fn decode(value: &Value) -> Option<Report> {
            let Value::List(fields) = value else {
                return None;
            };
            let [
                Value::Expr(result),
                Value::List(steps),
                Value::Integer(nanos),
                Value::Bool(budget_exhausted),
                proof,
            ] = fields.as_slice()
            else {
                return None;
            };
            Some(Report {
                result: *result,
                steps: steps.iter().map(step).collect::<Option<_>>()?,
                elapsed: Duration::from_nanos(integer(nanos)?),
                budget_exhausted: *budget_exhausted,
                evidence: evidence(proof)?,
            })
        }
        decode(&value).ok_or_else(|| {
            Error::new(
                ErrorKind::Internal,
                format!("operation `{operation}` did not return a report"),
            )
        })
    }
}

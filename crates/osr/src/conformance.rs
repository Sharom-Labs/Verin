//! Running an OSR Conformance suite (`<suite>.cases.json`, schema
//! `schemas/cases.schema.json` of OpenSymbolicRules/Conformance) against
//! the reference engine: a case passes when the result, the sequence of
//! rule ids, and normality all equal the case's (V1-T-005).

use std::path::Path;

use serde_json::Value;

use crate::format::FormatError;
use crate::format::json::Object;
use crate::format::openmath::read_term;
use crate::format::ruleset::read_ruleset_value;
use crate::model::Domain;
use crate::reference::{Selection, eligible, rewrite};

/// The outcome of one suite.
#[derive(Clone, Debug, Default)]
pub struct SuiteReport {
    pub suite: String,
    pub cases: usize,
    pub passed: usize,
    /// Cases whose trace applies at least one rule.
    pub rewriting_cases: usize,
    /// `(case id, what differed)`, at most the first 20.
    pub failures: Vec<(String, String)>,
}

fn read_json(path: &Path) -> Result<Value, FormatError> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| FormatError::at(&path.display().to_string(), e.to_string()))?;
    serde_json::from_str(&text)
        .map_err(|e| FormatError::at(&path.display().to_string(), format!("not JSON: {e}")))
}

/// Runs the suite in `cases_path` (its rule set is named in the file,
/// relative to it).
pub fn run_suite(cases_path: &Path) -> Result<SuiteReport, FormatError> {
    let suite = read_json(cases_path)?;
    let top = Object::new(
        &suite,
        "$",
        &[
            "osr_format",
            "suite",
            "ruleset",
            "source_digest",
            "semantics",
            "cases",
        ],
        &[],
    )?;
    let directory = cases_path.parent().unwrap_or(Path::new("."));
    let rules = read_ruleset_value(&read_json(&directory.join(top.string("ruleset")?))?)?;
    if top.string("source_digest")? != rules.build.source_digest {
        return Err(FormatError::at(
            "$.source_digest",
            "the suite and its rule set were generated from different sources",
        ));
    }
    let semantics = top.object("semantics")?;
    let domain = semantics
        .get("domain")
        .and_then(Value::as_str)
        .and_then(Domain::parse)
        .ok_or_else(|| FormatError::at("$.semantics.domain", "unknown domain"))?;
    let fuel = semantics
        .get("fuel")
        .and_then(Value::as_u64)
        .ok_or_else(|| FormatError::at("$.semantics.fuel", "a positive integer is expected"))?
        as usize;
    let mut report = SuiteReport {
        suite: top.string("suite")?.into(),
        ..SuiteReport::default()
    };
    let selection = Selection {
        domain,
        certified_only: true,
    };
    for (i, case) in top.array("cases")?.iter().enumerate() {
        let path = format!("$.cases[{i}]");
        let case = Object::new(
            case,
            &path,
            &["id", "profile", "input", "expected", "trace", "normal"],
            &[],
        )?;
        let id = case.string("id")?.to_string();
        report.cases += 1;
        let trace: Vec<&str> = case
            .array("trace")?
            .iter()
            .map(|t| t.as_str().unwrap_or_default())
            .collect();
        if !trace.is_empty() {
            report.rewriting_cases += 1;
        }
        let outcome = (|| -> Result<Option<String>, FormatError> {
            let input = read_term(case.value("input")?, &case.place("input"))?;
            let expected = read_term(case.value("expected")?, &case.place("expected"))?;
            let rules = eligible(&rules, case.string("profile")?, selection)
                .map_err(|e| FormatError::at(&path, format!("unknown profile {}", e.0)))?;
            let result = rewrite(&input, &rules, domain, fuel);
            let applied: Vec<&str> = result.steps.iter().map(|s| s.rule.as_str()).collect();
            Ok(if result.term != expected {
                Some(format!("result {} expected {}", result.term, expected))
            } else if applied != trace {
                Some(format!("trace {applied:?} expected {trace:?}"))
            } else if result.exhausted == case.boolean("normal")? {
                Some("normality differs".into())
            } else {
                None
            })
        })();
        match outcome {
            Ok(None) => report.passed += 1,
            Ok(Some(difference)) => {
                if report.failures.len() < 20 {
                    report.failures.push((id, difference));
                }
            }
            Err(error) => {
                if report.failures.len() < 20 {
                    report.failures.push((id, error.to_string()));
                }
            }
        }
    }
    Ok(report)
}

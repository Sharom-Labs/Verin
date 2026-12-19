//! `verin-osr-rules import SOURCE OUTPUT [KEY=VALUE...]`: reads and checks an OSR v1
//! rule set, keeps the rules certified in some domain (profiles keep their
//! order), and writes the compact form with the given header lines (the
//! pin). `just osr-import` passes the pin.
//!
//! `verin-osr-rules import-extension EXTENSION RULES OUTPUT [KEY=VALUE...]`: reads
//! the records of the extension `fractional_powers/1`
//! (`integration.fractional_powers.json`) against their rule set, keeps the
//! certified proofs of rules the pinned data selects, and writes them one per
//! line with the given header lines (`verin_osr::data::fractional`).
//!
//! `verin-osr-rules conformance CASES...`: runs Conformance suites against the
//! reference engine and prints the pass counts.

use std::collections::BTreeMap;
use std::path::Path;
use std::process::ExitCode;

use verin_osr::data::fractional;
use verin_osr::format::{compact, ruleset};
use verin_osr::model::{Domain, RuleSet};

fn import(source: &Path, output: &Path, header: &[String]) -> Result<(), String> {
    let text = std::fs::read_to_string(source).map_err(|e| e.to_string())?;
    let all = ruleset::read_ruleset(&text).map_err(|e| e.to_string())?;
    let keep: Vec<bool> = all
        .rules
        .iter()
        .map(|r| r.verification.iter().any(|v| v.certified))
        .collect();
    let mut new_index = Vec::new();
    let mut rules = Vec::new();
    for (rule, &kept) in all.rules.iter().zip(&keep) {
        new_index.push(rules.len());
        if kept {
            rules.push(rule.clone());
        }
    }
    let profiles = all
        .profiles
        .iter()
        .map(|(name, indices)| {
            let kept = indices
                .iter()
                .filter(|&&i| keep[i])
                .map(|&i| new_index[i])
                .collect();
            (name.clone(), kept)
        })
        .collect();
    let selected = RuleSet {
        rules,
        profiles,
        ..all.clone()
    };
    let mut fields = BTreeMap::new();
    for pair in header {
        let (key, value) = pair
            .split_once('=')
            .ok_or_else(|| format!("{pair:?}: KEY=VALUE expected"))?;
        fields.insert(key.to_string(), value.to_string());
    }
    fields.insert("selection".into(), "certified in some domain".into());
    fields.insert(
        "selected".into(),
        format!("{} of {} rules", selected.rules.len(), all.rules.len()),
    );
    let written = compact::write_ruleset(&selected, &fields);
    let (read_back, _) = compact::read_ruleset(&written).map_err(|e| e.to_string())?;
    if read_back != selected {
        return Err("the compact form does not read back to the same rules".into());
    }
    std::fs::write(output, written).map_err(|e| e.to_string())?;
    println!(
        "wrote {} ({} of {} rules)",
        output.display(),
        selected.rules.len(),
        all.rules.len()
    );
    Ok(())
}

fn import_extension(
    extension: &Path,
    rules: &Path,
    output: &Path,
    header: &[String],
) -> Result<(), String> {
    let read = |path: &Path| -> Result<serde_json::Value, String> {
        let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        serde_json::from_str(&text).map_err(|e| format!("{}: {e}", path.display()))
    };
    let all = ruleset::read_ruleset_value(&read(rules)?).map_err(|e| e.to_string())?;
    let value = read(extension)?;
    let text = |v: &serde_json::Value, key: &str| -> Result<String, String> {
        v.get(key)
            .and_then(|s| s.as_str())
            .map(String::from)
            .ok_or_else(|| format!("{key:?}: a string is expected"))
    };
    let semantics = value.get("extension").ok_or("no \"extension\" object")?;
    if text(semantics, "id")? != fractional::EXTENSION {
        return Err(format!("not the extension {}", fractional::EXTENSION));
    }
    if text(&value, "ruleset")? != all.name || text(&value, "osr_format")? != all.osr_format {
        return Err("the records are not for this rule set".into());
    }
    let build = value.get("build").ok_or("no \"build\" object")?;
    if text(build, "source_digest")? != all.build.source_digest {
        return Err("the records and the rules come from different sources".into());
    }
    let mut proofs = Vec::new();
    for record in value
        .get("records")
        .and_then(|r| r.as_array())
        .ok_or("no \"records\" array")?
    {
        let id = text(record, "id")?;
        let rule = all
            .rule(&id)
            .ok_or_else(|| format!("{id}: not a rule of the rule set"))?;
        if !rule.verification.iter().any(|v| v.certified) {
            return Err(format!("{id}: the pinned data does not select this rule"));
        }
        for v in record
            .get("verification")
            .and_then(|v| v.as_array())
            .ok_or_else(|| format!("{id}: no verification"))?
        {
            let domain = Domain::parse(&text(v, "domain")?)
                .ok_or_else(|| format!("{id}: unknown domain"))?;
            let theorem = text(v, "theorem")?;
            let statement = text(v, "statement")?;
            if text(v, "extension")? != fractional::EXTENSION
                || text(v, "status")? != "proved"
                || !statement.starts_with("OSR.Calculus.CRule.HoldsF ")
                || !statement.ends_with(&format!(" OSR.Domain.{}", domain.name()))
            {
                return Err(format!("{id}: not a proof under {}", fractional::EXTENSION));
            }
            if v.get("certified").and_then(|c| c.as_bool()) == Some(true) {
                proofs.push((id.clone(), domain, theorem));
            }
        }
    }
    let mut fields = BTreeMap::new();
    for pair in header {
        let (key, value) = pair
            .split_once('=')
            .ok_or_else(|| format!("{pair:?}: KEY=VALUE expected"))?;
        fields.insert(key.to_string(), value.to_string());
    }
    fields.insert("extension".into(), fractional::EXTENSION.into());
    fields.insert("ruleset".into(), all.name.clone());
    fields.insert("source_digest".into(), all.build.source_digest.clone());
    fields.insert("selection".into(), "certified proofs".into());
    let written = fractional::write(&fields, &proofs);
    if fractional::read(&written)? != proofs {
        return Err("the extension records do not read back".into());
    }
    std::fs::write(output, written).map_err(|e| e.to_string())?;
    println!(
        "wrote {} ({} certified proofs)",
        output.display(),
        proofs.len()
    );
    Ok(())
}

fn conformance(paths: &[String]) -> Result<bool, String> {
    let mut all_passed = true;
    for path in paths {
        let report = verin_osr::conformance::run_suite(Path::new(path))
            .map_err(|e| format!("{path}: {e}"))?;
        println!(
            "{}: {} of {} cases pass ({} apply a rule)",
            report.suite, report.passed, report.cases, report.rewriting_cases
        );
        for (id, difference) in &report.failures {
            println!("  FAIL {id}: {difference}");
        }
        all_passed &= report.passed == report.cases;
    }
    Ok(all_passed)
}

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let result = match arguments.split_first() {
        Some((command, rest)) if command == "import" && rest.len() >= 2 => {
            import(Path::new(&rest[0]), Path::new(&rest[1]), &rest[2..]).map(|()| true)
        }
        Some((command, rest)) if command == "import-extension" && rest.len() >= 3 => {
            import_extension(
                Path::new(&rest[0]),
                Path::new(&rest[1]),
                Path::new(&rest[2]),
                &rest[3..],
            )
            .map(|()| true)
        }
        Some((command, rest)) if command == "conformance" && !rest.is_empty() => conformance(rest),
        _ => Err(
            "usage: verin-osr-rules import SOURCE OUTPUT [KEY=VALUE...] | \
             verin-osr-rules import-extension EXTENSION RULES OUTPUT [KEY=VALUE...] | \
             verin-osr-rules conformance CASES..."
                .into(),
        ),
    };
    match result {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(message) => {
            eprintln!("verin-osr-rules: {message}");
            ExitCode::FAILURE
        }
    }
}

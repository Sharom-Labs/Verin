//! `osr-rules import SOURCE OUTPUT [KEY=VALUE...]`: reads and checks an OSR v1
//! rule set, keeps the rules certified in some domain (profiles keep their
//! order), and writes the compact form with the given header lines (the
//! pin). `just osr-import` passes the pin.
//!
//! `osr-rules conformance CASES...`: runs Conformance suites against the
//! reference engine and prints the pass counts.

use std::collections::BTreeMap;
use std::path::Path;
use std::process::ExitCode;

use verin_osr::format::{compact, ruleset};
use verin_osr::model::RuleSet;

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
        Some((command, rest)) if command == "conformance" && !rest.is_empty() => conformance(rest),
        _ => Err(
            "usage: osr-rules import SOURCE OUTPUT [KEY=VALUE...] | osr-rules conformance CASES..."
                .into(),
        ),
    };
    match result {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(message) => {
            eprintln!("osr-rules: {message}");
            ExitCode::FAILURE
        }
    }
}

//! Reading Lean's output: error positions and `#print axioms` reports.

/// The axioms every Mathlib proof may use; anything else (`sorryAx`, an
/// `axiom` declared somewhere, `Lean.ofReduceBool` from `native_decide`)
/// rejects a claim.
pub(crate) const STANDARD_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

/// The lines (1-based) of `file` where Lean reported an error.
pub(crate) fn error_lines(output: &str, file: &str) -> Vec<usize> {
    let prefix = format!("{file}:");
    output
        .lines()
        .filter_map(|line| {
            let rest = line.strip_prefix(&prefix)?;
            let (number, rest) = rest.split_once(':')?;
            let (_column, rest) = rest.split_once(':')?;
            rest.trim_start()
                .starts_with("error")
                .then(|| number.parse().ok())?
        })
        .collect()
}

/// Whether any error was reported without a position in `file`.
pub(crate) fn has_unplaced_error(output: &str, file: &str) -> bool {
    let mut nested = None;
    for line in output.lines() {
        if let Some(located) = line.strip_prefix(file) {
            nested = located.split_once(": error: ").and_then(|(_, message)| {
                (message.starts_with("Tactic `")
                    && message.ends_with("failed with a nested error:"))
                .then_some(message)
            });
        } else if line.contains("error:") && Some(line) != nested {
            return true;
        }
    }
    false
}

/// Whether Lean's `output` holds exactly one `#print axioms` report for
/// `name`, and that report lists standard axioms only (`propext`,
/// `Classical.choice`, `Quot.sound`).
///
/// Every line that starts with `'name' ` counts as a report for `name`, well
/// formed or not: a second one (such as a forged line in a neighbouring
/// claim's message) rejects the claim instead of lending it acceptance.
/// Public so tests can check the parser on forged output; [`check`](crate::check)
/// is what uses it.
pub fn standard_axioms_only(output: &str, name: &str) -> bool {
    let quoted = format!("'{name}' ");
    // Lean prints the report at the start of a line; claims may not print
    // anything themselves (see `FORBIDDEN`).
    let mut reports = output
        .lines()
        .filter_map(|line| line.trim_end().strip_prefix(&quoted));
    let (Some(report), None) = (reports.next(), reports.next()) else {
        return false;
    };
    if report == "does not depend on any axioms" {
        return true;
    }
    report
        .strip_prefix("depends on axioms: [")
        .and_then(|rest| rest.strip_suffix(']'))
        .is_some_and(|list| {
            list.split(',')
                .all(|axiom| STANDARD_AXIOMS.contains(&axiom.trim()))
        })
}

/// Lean's error messages from lines `first` to `last` (inclusive), for a
/// rejection's reason.
pub(crate) fn messages_in(output: &str, file: &str, first: usize, last: usize) -> String {
    let prefix = format!("{file}:");
    let mut keep = false;
    let mut out = String::new();
    for line in output.lines() {
        if let Some(rest) = line.strip_prefix(&prefix) {
            let number = rest
                .split_once(':')
                .and_then(|(number, _)| number.parse::<usize>().ok());
            keep = number.is_some_and(|n| (first..=last).contains(&n)) && rest.contains(": error");
        } else if line.starts_with('\'') {
            keep = false;
        }
        if keep {
            out.push_str(line);
            out.push('\n');
        }
    }
    out
}

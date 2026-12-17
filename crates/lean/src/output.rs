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
    output
        .lines()
        .any(|line| line.contains("error") && !line.starts_with(file) && line.contains("error:"))
}

/// Whether Lean reported that `name` depends on standard axioms only.
pub(crate) fn standard_axioms_only(output: &str, name: &str) -> bool {
    let report = format!("'{name}' depends on axioms: [");
    let none = format!("'{name}' does not depend on any axioms");
    // Lean prints the report at the start of a line; claims may not print
    // anything themselves (see `FORBIDDEN`).
    output.lines().any(|line| {
        if line.trim_end() == none {
            return true;
        }
        let Some(list) = line
            .strip_prefix(&report)
            .and_then(|rest| rest.trim_end().strip_suffix(']'))
        else {
            return false;
        };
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

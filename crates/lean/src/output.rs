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
    output.lines().any(|line| {
        if line.contains(&none) {
            return true;
        }
        let Some(start) = line.find(&report) else {
            return false;
        };
        let Some(list) = line[start + report.len()..].strip_suffix(']') else {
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn errors_and_axioms_are_read() {
        let output = "/t/a.lean:7:2: error: unsolved goals\nx : ℂ\n\
                      /t/a.lean:9:0: warning: unused\n\
                      'C.one' depends on axioms: [propext, Classical.choice, Quot.sound]\n\
                      'C.two' depends on axioms: [propext, sorryAx]\n\
                      'C.three' does not depend on any axioms\n";
        assert_eq!(error_lines(output, "/t/a.lean"), vec![7]);
        assert!(standard_axioms_only(output, "C.one"));
        assert!(!standard_axioms_only(output, "C.two"));
        assert!(standard_axioms_only(output, "C.three"));
        assert!(!standard_axioms_only(output, "C.four"));
        assert_eq!(
            messages_in(output, "/t/a.lean", 5, 8),
            "/t/a.lean:7:2: error: unsolved goals\nx : ℂ\n"
        );
        assert!(!has_unplaced_error(output, "/t/a.lean"));
        assert!(has_unplaced_error("error: no such file", "/t/a.lean"));
    }
}

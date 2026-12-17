//! What is sent to Lean and what comes back.

/// One theorem to check: `theorem <name> <statement> := by <proof>`, with
/// the modules it needs. The name is chosen by [`check`](crate::check)
/// from the content, so equal claims share a cache entry.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct LeanClaim {
    /// Modules to import (`Mathlib.Tactic.Ring`, `Cedar.Rules.Domains`).
    pub imports: Vec<String>,
    /// Binders, hypotheses, and the proposition, as after the theorem's
    /// name: `(x : ℂ) : x + 0 = x`.
    pub statement: String,
    /// The tactic block after `by`, each line indented by two spaces.
    pub proof: String,
}

/// Lean's verdict on one claim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Lean exited 0 on a file holding the claim, and its proof uses only
    /// the standard axioms.
    Accepted,
    /// Lean rejected the claim (an error inside it, a nonstandard axiom,
    /// or text that is not allowed); the reason is Lean's own message
    /// where there is one.
    Rejected(String),
}

/// Words a claim may not contain. The text is generated, but nothing that
/// could change what a theorem means or skip a check gets through:
/// `sorry`, new axioms, opaque implementations, options, commands that end
/// the file early, and declarations other than the one theorem.
const FORBIDDEN: &[&str] = &[
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "implemented_by",
    "extern",
    "unsafe",
    "partial",
    "opaque",
    "set_option",
    "#exit",
    "import",
    "open",
    "namespace",
    "section",
    "end",
    "macro",
    "syntax",
    "elab",
    "notation",
    "infix",
    "prefix",
    "postfix",
    "attribute",
    "instance",
    "theorem",
    "lemma",
    "def",
    "abbrev",
    "variable",
    "universe",
    "@[",
    "decreasing_by",
    "termination_by",
    "debug",
    "run_tac",
    "run_cmd",
    "#eval",
];

impl LeanClaim {
    /// Why this claim may not be sent to Lean, if it may not.
    pub(crate) fn refusal(&self) -> Option<String> {
        for module in &self.imports {
            let allowed = (module.starts_with("Mathlib.") || module.starts_with("Cedar."))
                && module
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || c == '.' || c == '_');
            if !allowed {
                return Some(format!("the import '{module}' is not allowed"));
            }
        }
        for text in [&self.statement, &self.proof] {
            for word in FORBIDDEN {
                if contains_word(text, word) {
                    return Some(format!("the claim contains '{word}'"));
                }
            }
            if text.contains("/-") || text.contains("-/") {
                return Some("the claim contains a block comment".into());
            }
        }
        if self.statement.contains(":=") {
            return Some("the statement contains ':='".into());
        }
        None
    }
}

/// Whether `word` occurs in `text` not as part of a longer identifier.
fn contains_word(text: &str, word: &str) -> bool {
    let identifier = |c: char| c.is_alphanumeric() || c == '_' || c == '\'' || c == '.';
    text.match_indices(word).any(|(start, _)| {
        let before = text[..start].chars().next_back();
        let after = text[start + word.len()..].chars().next();
        let word_like = word.chars().next().is_some_and(char::is_alphanumeric);
        !word_like || (!before.is_some_and(identifier) && !after.is_some_and(identifier))
    })
}

#[cfg(test)]
mod tests {
    use super::contains_word;

    #[test]
    fn words_are_whole_identifiers() {
        assert!(contains_word("by sorry", "sorry"));
        assert!(!contains_word("sorry_count", "sorry"));
        assert!(!contains_word("Complex.cpow_one", "end"));
        assert!(contains_word("x\nend", "end"));
        assert!(contains_word("a @[simp] b", "@["));
    }
}

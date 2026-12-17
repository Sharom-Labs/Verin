//! Pattern matching, rules, and rule sets compiled into decision trees.
//!
//! See `docs/design/rewriting.md`. In short:
//!
//! - A placeholder ([`pattern_variable`]) is the expression
//!   `pattern_variable(name, domain, matches, default)`. It is never a
//!   workspace symbol. Its domain's facts ride on the node, and every
//!   expression above it has the `HAS_PATTERN_VARIABLE` fact.
//! - A rule ([`rule`]) is `rule(lambda(n, tuple(pattern, becomes,
//!   condition)))`: it binds its placeholders like a lambda, so rules equal
//!   up to renaming are the same node. [`as_equation`] states what a rule
//!   would mean.
//! - A [`RuleSet`] compiles rules for matching behind a decision tree; the
//!   first rule (in order) whose pattern matches and whose condition is
//!   proved fires. [`replace_matching`] applies a rule set throughout an
//!   expression and records one step per rewrite.
//!
//! The matcher is syntactic, plus commutative and associative-commutative
//! matching for functions registered as such (`add`, `multiply`); see
//! `matching` for the search and its cost.

mod conditions;
mod functions;
mod matching;
mod names;
mod operations;
mod replace;
mod rule;
mod rule_set;
mod substitute;
mod variable;

use cedar_kernel::{RegistrationError, RegistryBuilder};

pub use replace::{Order, ReplaceOptions, replace_matching};
pub use rule::{as_equation, is_rule, rule};
pub use rule_set::{Rewrite, RuleEntry, RuleSet};
pub use variable::{PatternVariableOptions, pattern_variable, pattern_variables};

/// The operations this crate implements, for registries built in tests.
pub const OPERATION_NAMES: &[&str] = operations::NAMES;

/// Registers `pattern_variable` and `rule` and this crate's operations.
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    functions::register(builder)?;
    operations::register(builder)
}

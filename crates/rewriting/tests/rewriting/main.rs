//! Rewriting contract tests: public behavior only. Modules mirror `src/`;
//! property tests use the seeded generator in `support`.

mod support;

mod conditions;
mod decision;
mod instantiation;
mod matching;
mod measurement;
mod operations;
mod properties;
mod replace;
mod rule;
mod rule_set;
mod structure;
mod variable;

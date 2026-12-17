//! Rule sets as Cedar uses them: the fields of an OSR v1 rule set that
//! matter for applying and citing rules. Informative fields (descriptions,
//! findings, provenance, registry justifications) stay in the source file,
//! which the pin identifies.

use std::collections::BTreeMap;

use crate::term::{Symbol, Term};

/// A verification domain (V1-S-001).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Domain {
    Real,
    Complex,
    Boolean,
}

impl Domain {
    pub fn name(self) -> &'static str {
        match self {
            Domain::Real => "real",
            Domain::Complex => "complex",
            Domain::Boolean => "boolean",
        }
    }

    pub fn parse(text: &str) -> Option<Domain> {
        Some(match text {
            "real" => Domain::Real,
            "complex" => Domain::Complex,
            "boolean" => Domain::Boolean,
            _ => return None,
        })
    }
}

/// The status of a verification record (V1-V-001).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Status {
    Proved,
    Unproved,
    Counterexample,
    Unsupported,
    /// The generator failed for this record (allowed by the schema).
    GenerationError,
}

impl Status {
    pub fn name(self) -> &'static str {
        match self {
            Status::Proved => "proved",
            Status::Unproved => "unproved",
            Status::Counterexample => "counterexample",
            Status::Unsupported => "unsupported",
            Status::GenerationError => "generation_error",
        }
    }

    pub fn parse(text: &str) -> Option<Status> {
        Some(match text {
            "proved" => Status::Proved,
            "unproved" => Status::Unproved,
            "counterexample" => Status::Counterexample,
            "unsupported" => Status::Unsupported,
            "generation_error" => Status::GenerationError,
            _ => return None,
        })
    }
}

/// One verification record: a rule's status in one domain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Verification {
    pub domain: Domain,
    pub status: Status,
    /// V1-V-003: proved, and every symbol's interpretation reviewed or
    /// formally related in this domain.
    pub certified: bool,
    /// The Lean theorem: of the statement for `Proved`, of its negation for
    /// `Counterexample`; none for `Unproved` (V1-V-006).
    pub theorem: Option<String>,
}

/// A matching constraint (V1-R-005b): the subterm matched by `variable`
/// does not mention, free, the variable the input binds at `of`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Independence {
    pub variable: String,
    pub of: String,
}

/// An oriented rule (V1-R-003: `forward`; V1-R-004: `defined_pattern`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rule {
    pub id: String,
    pub legacy_id: Option<String>,
    pub priority: i64,
    pub variables: Vec<String>,
    pub independent: Vec<Independence>,
    pub pattern: Term,
    pub replacement: Term,
    pub conditions: Vec<Term>,
    pub verification: Vec<Verification>,
}

impl Rule {
    /// The record for `domain`, if the rule is stated there.
    pub fn record(&self, domain: Domain) -> Option<&Verification> {
        self.verification.iter().find(|v| v.domain == domain)
    }

    /// Certified in `domain` (V1-V-003), the default for applying it
    /// (V1-C-002).
    pub fn is_certified(&self, domain: Domain) -> bool {
        self.record(domain).is_some_and(|v| v.certified)
    }

    /// Lean proves the rule false in `domain`: never applied there.
    pub fn is_refuted(&self, domain: Domain) -> bool {
        self.record(domain)
            .is_some_and(|v| v.status == Status::Counterexample)
    }
}

/// Where a rule set's records were generated (V1-V-001, V1-F-002).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Build {
    pub source_digest: String,
    pub lean_toolchain: String,
    pub mathlib_revision: String,
    pub generator: String,
}

/// A loaded rule set: rules in file order, profiles as rule indices in
/// priority order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuleSet {
    pub name: String,
    pub osr_format: String,
    pub build: Build,
    pub symbols: Vec<Symbol>,
    pub rules: Vec<Rule>,
    pub profiles: BTreeMap<String, Vec<usize>>,
}

impl RuleSet {
    pub fn rule(&self, id: &str) -> Option<&Rule> {
        self.rules.iter().find(|r| r.id == id)
    }

    /// The rules of `profile`, in order.
    pub fn profile(&self, profile: &str) -> Option<impl Iterator<Item = &Rule>> {
        self.profiles
            .get(profile)
            .map(|indices| indices.iter().map(|&i| &self.rules[i]))
    }
}

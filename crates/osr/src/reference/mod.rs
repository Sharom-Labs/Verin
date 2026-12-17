//! The OSR v1 reference strategy (V1-T-002), as the Lean reference
//! rewriters `OSR.normalize` and `OSR.Calculus.rewrite` define it and the
//! Conformance suites check: outermost-leftmost, one rewrite per step,
//! rules in profile order, syntactic matching on OSR terms.
//!
//! This engine works on OSR terms only and exists to show that Cedar
//! reads rule sets exactly as OSR means them (conformance). Cedar's own
//! use of the rules (Rubi integration) matches Cedar expressions modulo
//! associativity and commutativity; see docs/design/osr.md.

pub mod conditions;
mod matching;

use crate::model::{Domain, Rule, RuleSet, Status};
use crate::term::Term;

pub use matching::{Bindings, match_pattern, substitute};

/// Which rules of a profile the reference engine uses.
#[derive(Clone, Copy, Debug)]
pub struct Selection {
    pub domain: Domain,
    /// Only rules certified in `domain` (V1-C-002). Refuted rules are
    /// never used either way.
    pub certified_only: bool,
}

/// One applied rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    pub rule: String,
    pub theorem: Option<String>,
    pub certified: bool,
}

/// The result of [`rewrite`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rewritten {
    pub term: Term,
    pub steps: Vec<Step>,
    /// The budget ran out while a rule still applied.
    pub exhausted: bool,
}

/// Unknown profile.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnknownProfile(pub String);

fn is_calculus_rule(rule: &Rule) -> bool {
    matches!(&rule.pattern, Term::Apply(head, _)
        if head.is("calculus1", "int") || head.is("calculus1", "diff") || head.is("limit1", "limit"))
}

/// The rules the reference engine applies: not refuted in the domain,
/// certified if asked, unconditional unless a calculus rule (whose
/// conditions are decided after matching), and without residual
/// integrals (the reference does not rewrite inside them, V1-R-005c).
pub fn eligible<'r>(
    rules: &'r RuleSet,
    profile: &str,
    selection: Selection,
) -> Result<Vec<&'r Rule>, UnknownProfile> {
    let profile_rules = rules
        .profile(profile)
        .ok_or_else(|| UnknownProfile(profile.into()))?;
    Ok(profile_rules
        .filter(|rule| {
            let Some(record) = rule.record(selection.domain) else {
                return false;
            };
            record.status != Status::Counterexample
                && (!selection.certified_only || record.certified)
                && (rule.conditions.is_empty() || is_calculus_rule(rule))
                && !rule.replacement.has_residual()
        })
        .collect())
}

fn independence_holds(rule: &Rule, bindings: &Bindings) -> bool {
    rule.independent.iter().all(|constraint| {
        let Some(Term::Variable(bound)) = bindings.get(&constraint.of) else {
            return false;
        };
        bindings
            .get(&constraint.variable)
            .is_none_or(|value| !value.mentions_free(bound))
    })
}

fn try_rules(term: &Term, rules: &[&Rule], domain: Domain) -> Option<(Term, Step)> {
    for rule in rules {
        let Some(bindings) = match_pattern(&rule.pattern, term, &rule.variables) else {
            continue;
        };
        if !independence_holds(rule, &bindings) {
            continue;
        }
        let decided = rule.conditions.iter().all(|c| {
            substitute(c, &bindings)
                .ok()
                .and_then(|c| conditions::decide(&c))
                == Some(true)
        });
        if !decided {
            continue;
        }
        let Ok(after) = substitute(&rule.replacement, &bindings) else {
            continue;
        };
        let record = rule.record(domain);
        return Some((
            after,
            Step {
                rule: rule.id.clone(),
                theorem: record.and_then(|r| r.theorem.clone()),
                certified: record.is_some_and(|r| r.certified),
            },
        ));
    }
    None
}

/// One outermost-leftmost step: the root with each rule in order, then the
/// arguments left to right, then a binding's body (never its variables).
fn step(term: &Term, rules: &[&Rule], domain: Domain) -> Option<(Term, Step)> {
    if let Some(found) = try_rules(term, rules, domain) {
        return Some(found);
    }
    match term {
        Term::Apply(head, arguments) => {
            for (i, argument) in arguments.iter().enumerate() {
                if let Some((rewritten, step)) = step(argument, rules, domain) {
                    let mut arguments = arguments.clone();
                    arguments[i] = rewritten;
                    return Some((Term::Apply(head.clone(), arguments), step));
                }
            }
            None
        }
        Term::Bind(binder, variables, body) => step(body, rules, domain).map(|(body, step)| {
            (
                Term::Bind(binder.clone(), variables.clone(), Box::new(body)),
                step,
            )
        }),
        _ => None,
    }
}

/// Rewrites `term` with `rules` until no rule applies or `fuel` steps are
/// spent.
pub fn rewrite(term: &Term, rules: &[&Rule], domain: Domain, fuel: usize) -> Rewritten {
    let mut current = term.clone();
    let mut steps = Vec::new();
    while steps.len() < fuel {
        match step(&current, rules, domain) {
            Some((next, applied)) => {
                current = next;
                steps.push(applied);
            }
            None => {
                return Rewritten {
                    term: current,
                    steps,
                    exhausted: false,
                };
            }
        }
    }
    let exhausted = step(&current, rules, domain).is_some();
    Rewritten {
        term: current,
        steps,
        exhausted,
    }
}

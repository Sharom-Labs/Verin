//! Syntactic first-order matching and substitution on OSR terms.

use std::collections::BTreeMap;

use crate::term::Term;

/// Pattern variable to matched term.
pub type Bindings = BTreeMap<String, Term>;

/// Matches `pattern` against `term`. A variable of `pattern` named in
/// `variables` is a pattern variable (repeated occurrences match equal
/// terms); any other part must be equal. A pattern binding's variables
/// bind the input's bound variables like pattern variables (V1-E-002a).
/// No associativity or commutativity.
pub fn match_pattern(pattern: &Term, term: &Term, variables: &[String]) -> Option<Bindings> {
    let mut bindings = Bindings::new();
    matches(pattern, term, variables, &mut bindings).then_some(bindings)
}

fn bind(name: &str, term: &Term, variables: &[String], bindings: &mut Bindings) -> bool {
    if !variables.iter().any(|v| v == name) {
        return matches!(term, Term::Variable(other) if other == name);
    }
    match bindings.get(name) {
        Some(bound) => bound == term,
        None => {
            bindings.insert(name.to_string(), term.clone());
            true
        }
    }
}

fn matches(pattern: &Term, term: &Term, variables: &[String], bindings: &mut Bindings) -> bool {
    match (pattern, term) {
        (Term::Variable(name), _) => bind(name, term, variables, bindings),
        (Term::Apply(p_head, p_arguments), Term::Apply(head, arguments)) => {
            p_head == head
                && p_arguments.len() == arguments.len()
                && p_arguments
                    .iter()
                    .zip(arguments)
                    .all(|(p, a)| matches(p, a, variables, bindings))
        }
        (Term::Bind(p_binder, p_bound, p_body), Term::Bind(binder, bound, body)) => {
            p_binder == binder
                && p_bound.len() == bound.len()
                && p_bound
                    .iter()
                    .zip(bound)
                    .all(|(p, b)| bind(p, &Term::Variable(b.clone()), variables, bindings))
                && matches(p_body, body, variables, bindings)
        }
        (Term::Apply(..) | Term::Bind(..), _) => false,
        // Symbols, integers (by value), and residual integrals: equality.
        _ => pattern == term,
    }
}

/// A bound variable was replaced by something other than a variable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NotAVariable;

/// Replaces every bound variable of `bindings` in `term`.
pub fn substitute(term: &Term, bindings: &Bindings) -> Result<Term, NotAVariable> {
    Ok(match term {
        Term::Variable(name) => bindings.get(name).cloned().unwrap_or_else(|| term.clone()),
        Term::Symbol(_) | Term::Integer(_) => term.clone(),
        Term::Apply(head, arguments) => Term::Apply(
            head.clone(),
            arguments
                .iter()
                .map(|a| substitute(a, bindings))
                .collect::<Result<_, _>>()?,
        ),
        Term::Bind(binder, bound, body) => {
            let bound = bound
                .iter()
                .map(|v| match bindings.get(v) {
                    None => Ok(v.clone()),
                    Some(Term::Variable(name)) => Ok(name.clone()),
                    Some(_) => Err(NotAVariable),
                })
                .collect::<Result<_, _>>()?;
            Term::Bind(binder.clone(), bound, Box::new(substitute(body, bindings)?))
        }
        Term::Residual { function, argument } => Term::Residual {
            function: Box::new(substitute(function, bindings)?),
            argument: Box::new(substitute(argument, bindings)?),
        },
    })
}

//! OSR v1 terms: the OpenMath fragment of V1-E-002 as plain data.
//!
//! Only symbols, variables, integers, applications of a symbol, bindings by
//! a symbol, and residual integrals exist. Nothing here knows JSON or
//! Verin; `format` reads files into terms, and the Verin bridge maps terms
//! to expressions.

use std::collections::BTreeSet;
use std::fmt;

/// An OpenMath symbol `cd#name` (CD base `http://www.openmath.org/cd`).
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Symbol {
    pub cd: String,
    pub name: String,
}

impl Symbol {
    pub fn new(cd: &str, name: &str) -> Symbol {
        Symbol {
            cd: cd.into(),
            name: name.into(),
        }
    }

    pub fn is(&self, cd: &str, name: &str) -> bool {
        self.cd == cd && self.name == name
    }

    /// The symbol's URI, as rule files list it.
    pub fn uri(&self) -> String {
        format!("{}/{}#{}", CD_BASE, self.cd, self.name)
    }
}

impl fmt::Display for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}#{}", self.cd, self.name)
    }
}

/// The only CD base of the fragment (V1-E-001).
pub const CD_BASE: &str = "http://www.openmath.org/cd";

/// A term of the fragment.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Term {
    /// `OMS`.
    Symbol(Symbol),
    /// `OMV`: a pattern variable in a rule, a constant in an input.
    Variable(String),
    /// `OMI` (a JSON integer; the fragment's integers fit 64 bits, and a
    /// larger one is rejected when read, never rounded).
    Integer(i64),
    /// `OMA` with a symbol applicant.
    Apply(Symbol, Vec<Term>),
    /// `OMBIND` with a symbol binder and at least one variable.
    Bind(Symbol, Vec<String>, Box<Term>),
    /// A residual integral (V1-E-002b): `int(λx. H)` applied to `x` or to
    /// an expression `g` of it. `function` is the `Apply` of
    /// `calculus1#int` to the lambda.
    Residual {
        function: Box<Term>,
        argument: Box<Term>,
    },
}

impl Term {
    pub fn apply(cd: &str, name: &str, arguments: Vec<Term>) -> Term {
        Term::Apply(Symbol::new(cd, name), arguments)
    }

    /// The variables of the term, bound ones included (rules declare every
    /// variable, bound or not: V1-R-002).
    pub fn variables(&self, out: &mut BTreeSet<String>) {
        match self {
            Term::Variable(name) => {
                out.insert(name.clone());
            }
            Term::Symbol(_) | Term::Integer(_) => {}
            Term::Apply(_, arguments) => arguments.iter().for_each(|a| a.variables(out)),
            Term::Bind(_, bound, body) => {
                out.extend(bound.iter().cloned());
                body.variables(out);
            }
            Term::Residual { function, argument } => {
                function.variables(out);
                argument.variables(out);
            }
        }
    }

    /// The free variables: those not bound by an enclosing `Bind`.
    pub fn free_variables(&self, out: &mut BTreeSet<String>) {
        match self {
            Term::Variable(name) => {
                out.insert(name.clone());
            }
            Term::Symbol(_) | Term::Integer(_) => {}
            Term::Apply(_, arguments) => arguments.iter().for_each(|a| a.free_variables(out)),
            Term::Bind(_, bound, body) => {
                let mut inner = BTreeSet::new();
                body.free_variables(&mut inner);
                out.extend(inner.into_iter().filter(|v| !bound.contains(v)));
            }
            Term::Residual { function, argument } => {
                function.free_variables(out);
                argument.free_variables(out);
            }
        }
    }

    /// Whether `name` occurs free.
    pub fn mentions_free(&self, name: &str) -> bool {
        match self {
            Term::Variable(v) => v == name,
            Term::Symbol(_) | Term::Integer(_) => false,
            Term::Apply(_, arguments) => arguments.iter().any(|a| a.mentions_free(name)),
            Term::Bind(_, bound, body) => {
                !bound.iter().any(|b| b == name) && body.mentions_free(name)
            }
            Term::Residual { function, argument } => {
                function.mentions_free(name) || argument.mentions_free(name)
            }
        }
    }

    /// Every symbol used, applicants, binders, and leaves alike.
    pub fn symbols(&self, out: &mut BTreeSet<Symbol>) {
        match self {
            Term::Symbol(s) => {
                out.insert(s.clone());
            }
            Term::Variable(_) | Term::Integer(_) => {}
            Term::Apply(head, arguments) => {
                out.insert(head.clone());
                arguments.iter().for_each(|a| a.symbols(out));
            }
            Term::Bind(binder, _, body) => {
                out.insert(binder.clone());
                body.symbols(out);
            }
            Term::Residual { function, argument } => {
                function.symbols(out);
                argument.symbols(out);
            }
        }
    }

    /// Whether the term contains a residual integral.
    pub fn has_residual(&self) -> bool {
        match self {
            Term::Residual { .. } => true,
            Term::Symbol(_) | Term::Variable(_) | Term::Integer(_) => false,
            Term::Apply(_, arguments) => arguments.iter().any(Term::has_residual),
            Term::Bind(_, _, body) => body.has_residual(),
        }
    }

    /// The residual integrals, outermost first, left to right.
    pub fn residuals<'t>(&'t self, out: &mut Vec<&'t Term>) {
        match self {
            Term::Residual { .. } => out.push(self),
            Term::Symbol(_) | Term::Variable(_) | Term::Integer(_) => {}
            Term::Apply(_, arguments) => arguments.iter().for_each(|a| a.residuals(out)),
            Term::Bind(_, _, body) => body.residuals(out),
        }
    }
}

impl fmt::Display for Term {
    /// The compact notation of `format::compact`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        crate::format::compact::write_term(f, self)
    }
}

//! Rendering only; this is outside the extracted semantic model.
//!
//! The resolver must supply exact signed decimal numerals (nonzero
//! denominator) and single, already-disambiguated Lean identifier tokens.
//! It must reserve `verin_member` for membership and resolve names
//! consistently across values, conditions and binders. The
//! printer emits no escaped user text. Operators have fixed Lean notation;
//! parentheses preserve tree boundaries, and n-ary chains use Lean's normal
//! associativity (the core's mathematical operators are associative).

use super::{Arithmetic, Ast, Connective, Domain, Function, Items, Relation, Sort};

pub enum Atom {
    Name(String),
    Integer(String),
    Rational(String, String),
}

/// Visit in source order, independent of the balancing of the sequence.
pub fn each<T, E>(items: &Items<T>, visit: &mut impl FnMut(&T) -> Result<(), E>) -> Result<(), E> {
    match items {
        Items::Empty => Ok(()),
        Items::One(item) => visit(item),
        Items::Pair(left, right) => {
            each(left, visit)?;
            each(right, visit)
        }
    }
}

pub fn print<E>(ast: &Ast, resolve: &mut dyn FnMut(usize) -> Result<Atom, E>) -> Result<String, E> {
    let mut text = String::new();
    write(ast, &mut text, resolve)?;
    Ok(text)
}

fn sort_name(sort: Sort) -> &'static str {
    match sort {
        Sort::Real => "ℝ",
        Sort::Complex => "ℂ",
    }
}

fn write<E>(
    ast: &Ast,
    text: &mut String,
    resolve: &mut dyn FnMut(usize) -> Result<Atom, E>,
) -> Result<(), E> {
    use std::fmt::Write;
    match ast {
        Ast::Literal(id, sort) => match resolve(*id)? {
            Atom::Integer(n) => write!(text, "({n} : {})", sort_name(*sort)).unwrap(),
            Atom::Rational(n, d) => write!(text, "(({n}) / ({d}) : {})", sort_name(*sort)).unwrap(),
            Atom::Name(_) => unreachable!("literal refers to a symbol"),
        },
        Ast::Variable(id) => match resolve(*id)? {
            Atom::Name(name) => text.push_str(&name),
            _ => unreachable!("variable refers to a literal"),
        },
        Ast::Cast(term) => {
            text.push('(');
            write(term, text, resolve)?;
            text.push_str(" : ℂ)");
        }
        Ast::Arithmetic(op, sort, terms) => {
            let (identity, separator) = match op {
                Arithmetic::Sum => (0, " + "),
                Arithmetic::Product => (1, " * "),
            };
            if matches!(terms, Items::Empty) {
                write!(text, "({identity} : {})", sort_name(*sort)).unwrap();
            } else {
                chain(terms, separator, text, resolve)?;
            }
        }
        Ast::Power(base, exponent) => binary(base, " ^ ", exponent, text, resolve)?,
        Ast::Apply(fun, sort, arg) => {
            if *fun == Function::Magnitude {
                let (begin, end) = match sort {
                    Sort::Real => ("(|", "| : ℝ)"),
                    Sort::Complex => ("(‖", "‖ : ℂ)"),
                };
                text.push_str(begin);
                write(arg, text, resolve)?;
                text.push_str(end);
            } else {
                text.push_str(match sort {
                    Sort::Real => "(Real.",
                    Sort::Complex => "(Complex.",
                });
                text.push_str(match fun {
                    Function::Sin => "sin ",
                    Function::Cos => "cos ",
                    Function::Sinh => "sinh ",
                    Function::Cosh => "cosh ",
                    Function::Exp => "exp ",
                    Function::Log => "log ",
                    Function::Tan => "tan ",
                    Function::Magnitude => unreachable!(),
                });
                write(arg, text, resolve)?;
                text.push(')');
            }
        }
        Ast::Truth(truth) => text.push_str(if *truth { "True" } else { "False" }),
        Ast::Connect(op, parts) => chain(
            parts,
            match op {
                Connective::And => " ∧ ",
                Connective::Or => " ∨ ",
                Connective::Implies => " → ",
            },
            text,
            resolve,
        )?,
        Ast::Not(inner) => {
            text.push_str("(¬ ");
            write(inner, text, resolve)?;
            text.push(')');
        }
        Ast::Compare(rel, left, right) => binary(
            left,
            match rel {
                Relation::Equal => " = ",
                Relation::NotEqual => " ≠ ",
                Relation::Less => " < ",
                Relation::LessEqual => " ≤ ",
                Relation::Greater => " > ",
                Relation::GreaterEqual => " ≥ ",
            },
            right,
            text,
            resolve,
        )?,
        Ast::Member(term, domain) => {
            let mut captures_n = false;
            let mut captures_q = false;
            let member = print(term, &mut |id| {
                let atom = resolve(id)?;
                if let Atom::Name(name) = &atom {
                    captures_n |= name == "n";
                    captures_q |= name == "q";
                }
                Ok(atom)
            })?;
            let n = if captures_n { "verin_member" } else { "n" };
            let q = if captures_q { "verin_member" } else { "q" };
            match domain {
                Domain::Complexes => text.push_str("True"),
                Domain::Reals => write!(text, "({member}.im = 0)").unwrap(),
                Domain::Rationals => write!(text, "(∃ {q} : ℚ, {member} = ({q} : ℂ))").unwrap(),
                Domain::Integers => write!(text, "(∃ {n} : ℤ, {member} = ({n} : ℂ))").unwrap(),
                Domain::Naturals => write!(text, "(∃ {n} : ℕ, {member} = ({n} : ℂ))").unwrap(),
                Domain::PositiveReals => write!(text, "(0 < {member})").unwrap(),
                Domain::NonnegativeReals => write!(text, "(0 ≤ {member})").unwrap(),
                Domain::NegativeReals => write!(text, "({member} < 0)").unwrap(),
                Domain::NonpositiveReals => write!(text, "({member} ≤ 0)").unwrap(),
            }
        }
        Ast::Nonzero(term) => {
            text.push('(');
            write(term, text, resolve)?;
            text.push_str(" ≠ 0)");
        }
        Ast::PowerDefined(base, exponent) => {
            text.push_str("(Verin.Rules.PowerDefined ");
            write(base, text, resolve)?;
            text.push(' ');
            write(exponent, text, resolve)?;
            text.push(')');
        }
    }
    Ok(())
}

fn binary<E>(
    a: &Ast,
    sep: &str,
    b: &Ast,
    text: &mut String,
    resolve: &mut dyn FnMut(usize) -> Result<Atom, E>,
) -> Result<(), E> {
    text.push('(');
    write(a, text, resolve)?;
    text.push_str(sep);
    write(b, text, resolve)?;
    text.push(')');
    Ok(())
}

fn chain<E>(
    items: &Items<Ast>,
    sep: &str,
    text: &mut String,
    resolve: &mut dyn FnMut(usize) -> Result<Atom, E>,
) -> Result<(), E> {
    text.push('(');
    let mut first = true;
    each(items, &mut |term| {
        if !first {
            text.push_str(sep);
        }
        first = false;
        write(term, text, resolve)
    })?;
    text.push(')');
    Ok(())
}

//! Polynomial consequences as Lean proofs. A goal `t = 0` follows from
//! hypotheses `h₁ = 0, …` when `t^m = Σ cᵢ hᵢ` for polynomials `cᵢ`.
//! Verin searches for the `cᵢ` (a Gröbner basis with cofactors) and Lean
//! checks the identity, stated in plain variables. The variables stand for
//! the symbols, the radicals `w^(1/n)` (with `vⁿ = w`), and the inverses of
//! denominators (with `b·v = 1`, once Lean has proved `b ≠ 0`).
//!
//! Nothing here is trusted: a wrong polynomial gives a proof that Lean
//! rejects.

mod real;

use crate::checkers::roots::reading::number;
use crate::checkers::solutions::witness::proposal;
use crate::lean::Terms;
use crate::lean::statement::POWERS;
use verin_execution::Run;
use verin_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, Integer, NodeView, Rational};
use verin_polynomials::{
    Monomial, MonomialOrder, MultivariateRationalPolynomial as Q, PolynomialError,
};

pub(super) use real::real_term;

pub(super) type Polynomial = Q;

/// The most variables of one identity.
const VARIABLES: usize = 12;
/// The largest exponent read, and the largest index of a radical.
const EXPONENT: i64 = 64;
/// The most hypotheses of a search with several of them, and the largest
/// total degree of their terms: larger systems can take very long.
const HYPOTHESES: usize = 10;
const DEGREE: u64 = 12;
/// The most terms printed for the multipliers of one identity.
const TERMS: usize = 256;

/// What a variable of the identities stands for.
#[derive(Clone, PartialEq, Eq)]
enum Meaning {
    Value(Expr),
    Root(Expr, i64),
    Inverse(Expr),
    /// The inverse of the difference of two sides that differ.
    Difference(Expr, Expr),
    Unknown,
    /// The inverse of a quadratic without real roots, by its hypothesis.
    Quadratic(String),
}

/// A hypothesis in Lean's context, `left = right`, as the polynomial
/// `left − right`.
struct Fact {
    polynomial: Q,
    name: String,
    /// Used only when the others don't suffice: a condition `l ≠ r`.
    last: bool,
}

/// The value the unknown has in one goal.
#[derive(Clone)]
pub(super) struct Binding {
    pub(super) unknown: Expr,
    pub(super) polynomial: Q,
    pub(super) text: String,
}

/// The variables and hypotheses of one goal, with the Lean lines that
/// introduce them.
pub(super) struct Identities<'c, 'w> {
    ctx: &'c Ctx<'w>,
    meanings: Vec<Meaning>,
    values: Vec<String>,
    facts: Vec<Fact>,
    /// Lean terms known to be nonzero by a hypothesis in the context.
    nonzero: Vec<String>,
    pub(super) lines: String,
    names: usize,
    /// Names of hypotheses `conj v = v`, when the unknown is real.
    real: Option<Vec<String>>,
    /// Lean terms known to be positive or negative by the conditions.
    signs: Vec<(Sign, String, Q)>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Sign {
    Positive,
    Negative,
}

/// `goal` as a tactic, each of its lines indented by `indent` spaces.
pub(super) fn indented(text: &str, indent: usize) -> String {
    let margin = " ".repeat(indent);
    text.lines()
        .map(|line| format!("{margin}{line}\n"))
        .collect()
}

/// Proves an equation from `name`, an equation with the same difference of
/// sides up to the order of operations and the notation of powers.
pub(super) fn bridge(name: &str) -> String {
    format!(
        "(by have verin_n := {name}; (try simp only [{POWERS}] at verin_n ⊢) <;> linear_combination verin_n)"
    )
}

impl<'c, 'w> Identities<'c, 'w> {
    pub(super) fn new(ctx: &'c Ctx<'w>) -> Self {
        Identities {
            ctx,
            meanings: Vec::new(),
            values: Vec::new(),
            facts: Vec::new(),
            nonzero: Vec::new(),
            lines: String::new(),
            names: 0,
            real: None,
            signs: Vec::new(),
        }
    }

    /// Names a part of a hypothesis, so that no tactic has to search for it.
    pub(super) fn part(&mut self, proof: &str) {
        let name = self.fresh("part");
        self.line(&format!("have {name} := {proof}"));
    }

    pub(super) fn run(&self) -> &Run {
        self.ctx.run()
    }

    fn fresh(&mut self, prefix: &str) -> String {
        self.names += 1;
        format!("verin_{prefix}{}", self.names)
    }

    fn line(&mut self, text: &str) {
        self.lines.push_str(text);
        self.lines.push('\n');
    }

    pub(super) fn constant(&self, q: Rational) -> Result<Option<Q>, Error> {
        proposal(Q::new(
            VARIABLES,
            MonomialOrder::GradedReverseLexicographic,
            vec![(Monomial::one(VARIABLES), q)],
            self.run(),
        ))
    }

    fn variable(&mut self, meaning: Meaning, value: String) -> Option<usize> {
        if let Some(i) = self.meanings.iter().position(|m| *m == meaning) {
            return Some(i);
        }
        if self.meanings.len() == VARIABLES {
            return None;
        }
        self.meanings.push(meaning);
        self.values.push(value);
        Some(self.meanings.len() - 1)
    }

    fn power(&self, variable: usize, exponent: u32) -> Result<Option<Q>, Error> {
        let monomial = Monomial::one(VARIABLES).with_exponent(variable, exponent);
        proposal(Q::new(
            VARIABLES,
            MonomialOrder::GradedReverseLexicographic,
            vec![(monomial, Rational::ONE)],
            self.run(),
        ))
    }

    pub(super) fn subtract(&self, a: &Q, b: &Q) -> Result<Option<Q>, Error> {
        proposal(a.subtract(b, self.run()))
    }

    fn multiply(&self, a: &Q, b: &Q) -> Result<Option<Q>, Error> {
        if a.terms().len().saturating_mul(b.terms().len()) > 1 << 14 {
            return Ok(None);
        }
        proposal(a.multiply(b, self.run()))
    }

    /// The unknown as a variable of its own, called `name` in Lean.
    pub(super) fn bind(&mut self, unknown: Expr, name: &str) -> Result<Option<Binding>, Error> {
        let Some(index) = self.variable(Meaning::Unknown, name.into()) else {
            return Ok(None);
        };
        Ok(self.power(index, 1)?.map(|polynomial| Binding {
            unknown,
            polynomial,
            text: name.into(),
        }))
    }

    /// A Lean term known to be nonzero from a hypothesis in the context.
    pub(super) fn assume_nonzero(&mut self, term: &str) {
        self.nonzero.push(term.into());
    }

    /// `name : left = right` is in the context.
    pub(super) fn assume(&mut self, name: &str, left: &Q, right: &Q) -> Result<bool, Error> {
        let Some(polynomial) = self.subtract(left, right)? else {
            return Ok(false);
        };
        self.facts.push(Fact {
            polynomial,
            name: name.into(),
            last: false,
        });
        Ok(true)
    }

    /// `e` as a polynomial in the variables, or `None` when it has another
    /// form. New radicals and denominators add their facts.
    pub(super) fn read(
        &mut self,
        terms: &mut Terms<'_, '_>,
        e: Expr,
        binding: Option<&Binding>,
    ) -> Result<Option<Q>, Error> {
        if let Some(b) = binding
            && e == b.unknown
        {
            return Ok(Some(b.polynomial.clone()));
        }
        if let Some(q) = number(self.ctx, e)? {
            return self.constant(q);
        }
        let ctx = self.ctx;
        if let NodeView::Call {
            function,
            arguments,
        } = ctx.view(e)?
        {
            let sum = function == BuiltinFunction::Add.id();
            if sum || function == BuiltinFunction::Multiply.id() {
                let start = Rational::from_integer(Integer::from_i64(i64::from(!sum)));
                let Some(mut total) = self.constant(start)? else {
                    return Ok(None);
                };
                for &argument in arguments {
                    let Some(part) = self.read(terms, argument, binding)? else {
                        return Ok(None);
                    };
                    let next = if sum {
                        proposal(total.add(&part, self.run()))?
                    } else {
                        self.multiply(&total, &part)?
                    };
                    let Some(next) = next else {
                        return Ok(None);
                    };
                    total = next;
                }
                return Ok(Some(total));
            }
            if function == BuiltinFunction::Power.id()
                && let &[base, exponent] = arguments
            {
                return self.read_power(terms, base, exponent, binding);
            }
        }
        // Any other value is a variable, also one that depends on the unknown.
        let Some(value) = self.text(terms, e, binding)? else {
            return Ok(None);
        };
        let known = self.meanings.contains(&Meaning::Value(e));
        let Some(index) = self.variable(Meaning::Value(e), value.clone()) else {
            return Ok(None);
        };
        if !known && matches!(ctx.view(e)?, NodeView::Symbol(_)) && terms.real_symbol(e)? {
            self.known_real(&value, "Complex.conj_ofReal _");
        }
        self.power(index, 1)
    }

    fn read_power(
        &mut self,
        terms: &mut Terms<'_, '_>,
        base: Expr,
        exponent: Expr,
        binding: Option<&Binding>,
    ) -> Result<Option<Q>, Error> {
        let Some(exponent) = number(self.ctx, exponent)? else {
            return Ok(None);
        };
        let (Some(p), Some(n)) = (
            exponent.numerator().to_i64(),
            exponent.denominator().to_i64(),
        ) else {
            return Ok(None);
        };
        if p.abs() > EXPONENT || n > EXPONENT {
            return Ok(None);
        }
        let Some(read) = self.read(terms, base, binding)? else {
            return Ok(None);
        };
        if n == 1 && p >= 0 {
            let Some(mut total) = self.constant(Rational::ONE)? else {
                return Ok(None);
            };
            for _ in 0..p {
                let Some(next) = self.multiply(&total, &read)? else {
                    return Ok(None);
                };
                total = next;
            }
            return Ok(Some(total));
        }
        let Some(text) = self.text(terms, base, binding)? else {
            return Ok(None);
        };
        if n == 1 {
            let Some(index) = self.inverse(base, &text, &read)? else {
                return Ok(None);
            };
            return self.power(index, p.unsigned_abs() as u32);
        }
        if p == 1 {
            return self.root(base, n, &text, &read);
        }
        Ok(None)
    }

    /// The Lean term of `e`, as it stands in the goal: the unknown replaced
    /// by its value there.
    fn text(
        &self,
        terms: &mut Terms<'_, '_>,
        e: Expr,
        binding: Option<&Binding>,
    ) -> Result<Option<String>, Error> {
        let term = match binding {
            Some(b) => terms.term_at(e, b.unknown, &b.text),
            None => terms.side(e).map(|s| s.term),
        };
        match term {
            Ok(text) => Ok(Some(text)),
            Err(error) if matches!(error.kind, ErrorKind::InvalidArgument { .. }) => Ok(None),
            Err(error) => Err(error),
        }
    }

    fn root(&mut self, base: Expr, n: i64, text: &str, radicand: &Q) -> Result<Option<Q>, Error> {
        let known = self.meanings.contains(&Meaning::Root(base, n));
        let value = format!("({text} ^ ((1) / ({n}) : ℂ))");
        let Some(index) = self.variable(Meaning::Root(base, n), value.clone()) else {
            return Ok(None);
        };
        if !known {
            let name = self.fresh("root");
            self.line(&format!("have {name} : {value} ^ {n} = {text} := by"));
            self.line(&format!(
                "  rw [show ((1) / ({n}) : ℂ) = (({n} : ℕ) : ℂ)⁻¹ by norm_num]"
            ));
            self.line("  exact Complex.cpow_nat_inv_pow _ (by norm_num)");
            let Some(power) = self.power(index, n as u32)? else {
                return Ok(None);
            };
            if !self.assume(&name, &power, radicand)? {
                return Ok(None);
            }
            let positive = if radicand.total_degree() == Some(0) {
                (!radicand.terms()[0].1.numerator().is_negative())
                    .then(|| "(by norm_num)".to_string())
            } else {
                self.signs
                    .iter()
                    .any(|(sign, term, _)| *sign == Sign::Positive && term == text)
                    .then(|| format!("(le_of_lt (by first | assumption | tauto : {text} > 0))"))
            };
            if let Some(positive) = positive {
                self.known_real(
                    &value,
                    &format!(
                        "by\n  rw [show ((1) / ({n}) : ℂ) = (({n} : ℕ) : ℂ)⁻¹ by norm_num]\n  exact Verin.Replay.realRoot {positive} {n}"
                    ),
                );
            }
        }
        self.power(index, 1)
    }

    /// The variable for `base⁻¹`. Lean first proves `base ≠ 0`: from a
    /// hypothesis that says so, or because `base = 0` contradicts the facts.
    fn inverse(&mut self, base: Expr, text: &str, read: &Q) -> Result<Option<usize>, Error> {
        if let Some(i) = self
            .meanings
            .iter()
            .position(|m| *m == Meaning::Inverse(base))
        {
            return Ok(Some(i));
        }
        let name = self.fresh("nonzero");
        if self.nonzero.iter().any(|t| t == text) {
            self.line(&format!(
                "have {name} : {text} ≠ 0 := by first | assumption | tauto"
            ));
        } else {
            let Some(contradiction) = self.refute(read)? else {
                return Ok(None);
            };
            self.line(&format!("have {name} : {text} ≠ 0 := by"));
            self.line(indented(&contradiction, 2).trim_end());
        }
        let Some(index) = self.variable(Meaning::Inverse(base), format!("({text})⁻¹")) else {
            return Ok(None);
        };
        let inverse = self.fresh("inverse");
        self.line(&format!("have {inverse} := mul_inv_cancel₀ {name}"));
        self.reciprocal(&inverse, read, index, false)?;
        Ok(Some(index))
    }

    /// `name : base * (variable) = 1`.
    fn reciprocal(
        &mut self,
        name: &str,
        base: &Q,
        variable: usize,
        last: bool,
    ) -> Result<(), Error> {
        let (Some(v), Some(one)) = (self.power(variable, 1)?, self.constant(Rational::ONE)?) else {
            return Ok(());
        };
        if let Some(product) = self.multiply(base, &v)?
            && let Some(polynomial) = self.subtract(&product, &one)?
        {
            self.facts.push(Fact {
                polynomial,
                name: name.into(),
                last,
            });
        }
        Ok(())
    }

    fn refute(&mut self, base: &Q) -> Result<Option<String>, Error> {
        let Some(one) = self.constant(Rational::ONE)? else {
            return Ok(None);
        };
        self.facts.push(Fact {
            polynomial: base.clone(),
            name: "verin_zero".into(),
            last: false,
        });
        let proof = self.consequence(&one, "1", 1);
        self.facts.pop();
        Ok(proof?
            .map(|proof| format!("intro verin_zero\n{proof}exact absurd verin_result one_ne_zero")))
    }

    /// Adds the sides of a condition `left = right` or `left ≠ right` that
    /// holds in this goal by propositional logic.
    pub(super) fn condition(
        &mut self,
        terms: &mut Terms<'_, '_>,
        left: Expr,
        right: Expr,
        equal: bool,
    ) -> Result<(), Error> {
        let (Some(l), Some(r)) = (
            self.text(terms, left, None)?,
            self.text(terms, right, None)?,
        ) else {
            return Ok(());
        };
        let zero = number(self.ctx, right)?.is_some_and(|q| q.is_zero());
        if !equal && zero {
            self.assume_nonzero(&l);
        }
        let (Some(a), Some(b)) = (
            self.read(terms, left, None)?,
            self.read(terms, right, None)?,
        ) else {
            return Ok(());
        };
        let name = self.fresh("case");
        let relation = if equal { "=" } else { "≠" };
        self.line(&format!(
            "have {name} : {l} {relation} {r} := by first | assumption | tauto"
        ));
        if equal {
            self.assume(&name, &a, &b)?;
            return Ok(());
        }
        let Some(difference) = self.subtract(&a, &b)? else {
            return Ok(());
        };
        let Some(index) = self.variable(Meaning::Difference(left, right), format!("({l} - {r})⁻¹"))
        else {
            return Ok(());
        };
        let inverse = self.fresh("inverse");
        self.line(&format!(
            "have {inverse} := mul_inv_cancel₀ (sub_ne_zero.mpr {name})"
        ));
        self.reciprocal(&inverse, &difference, index, true)
    }

    /// The product of `unknown − root` over `roots`, and its Lean text in
    /// the variables. An empty product is 1.
    pub(super) fn product(&self, unknown: &Q, roots: &[Q]) -> Result<Option<(Q, String)>, Error> {
        let Some(mut product) = self.constant(Rational::ONE)? else {
            return Ok(None);
        };
        let mut factors = Vec::new();
        for root in roots {
            let Some(factor) = self.subtract(unknown, root)? else {
                return Ok(None);
            };
            let Some(next) = self.multiply(&product, &factor)? else {
                return Ok(None);
            };
            product = next;
            factors.push(format!("({} - ({}))", print(unknown), print(root)));
        }
        let text = if factors.is_empty() {
            "1".into()
        } else {
            factors.join(" * ")
        };
        Ok(Some((product, text)))
    }

    /// Lean lines proving `verin_result : target = 0` from the facts, with
    /// `text` the target in the variables, because a power of it (at most
    /// `powers`) is a combination of them; `None` when the search fails.
    pub(super) fn consequence(
        &self,
        target: &Q,
        text: &str,
        powers: u32,
    ) -> Result<Option<String>, Error> {
        let every = self.facts.iter().any(|f| f.last);
        for all in [false, true] {
            if all && !every {
                break;
            }
            let used: Vec<&Fact> = self
                .facts
                .iter()
                .filter(|f| (all || !f.last) && !f.polynomial.is_zero())
                .collect();
            if let Some((power, multipliers)) = self.search(target, &used, powers)? {
                return Ok(self.identity(text, &used, power, &multipliers));
            }
        }
        Ok(None)
    }

    fn search(
        &self,
        target: &Q,
        facts: &[&Fact],
        powers: u32,
    ) -> Result<Option<(u32, Vec<Q>)>, Error> {
        if target.is_zero() {
            let zero = Q::zero(VARIABLES, MonomialOrder::GradedReverseLexicographic);
            return Ok(Some((1, vec![zero; facts.len()])));
        }
        let large = |q: &Q| q.total_degree().is_some_and(|d| d > DEGREE);
        if facts.is_empty()
            || facts.len() > HYPOTHESES
            || facts.len() > 1 && facts.iter().any(|f| large(&f.polynomial))
        {
            return Ok(None);
        }
        let run = self.run();
        let generators: Vec<Q> = facts.iter().map(|f| f.polynomial.clone()).collect();
        let basis = if generators.len() == 1 {
            None
        } else {
            let Some(basis) = proposal(Q::groebner_basis_with_cofactors(&generators, run))? else {
                return Ok(None);
            };
            Some(basis)
        };
        let mut raised = target.clone();
        for power in 1..=powers {
            let divisors = basis.as_ref().map_or(&generators, |b| &b.basis);
            let Some((quotients, rest)) = proposal(raised.reduce(divisors, run))? else {
                return Ok(None);
            };
            if rest.is_zero() {
                let multipliers = match &basis {
                    None => Some(quotients),
                    Some(b) => proposal(expressed(&quotients, &b.cofactors, facts.len(), run))?,
                };
                return Ok(multipliers.map(|m| (power, m)));
            }
            if power < powers {
                let Some(next) = self.multiply(&raised, target)? else {
                    return Ok(None);
                };
                raised = next;
            }
        }
        Ok(None)
    }

    fn identity(
        &self,
        text: &str,
        facts: &[&Fact],
        power: u32,
        multipliers: &[Q],
    ) -> Option<String> {
        if multipliers.iter().map(|m| m.terms().len()).sum::<usize>() > TERMS {
            return None;
        }
        let used: Vec<(&&Fact, &Q)> = facts
            .iter()
            .zip(multipliers)
            .filter(|(_, m)| !m.is_zero())
            .collect();
        let variables: Vec<String> = (0..self.meanings.len()).map(|i| format!("v{i}")).collect();
        let mut statement = String::new();
        let mut combination = Vec::new();
        let mut names = Vec::new();
        for (i, (fact, multiplier)) in used.iter().enumerate() {
            statement.push_str(&format!("{} = (0 : ℂ) → ", print(&fact.polynomial)));
            combination.push(format!("({}) * verin_h{i}", print(multiplier)));
            names.push(format!("verin_h{i}"));
        }
        let exponent = if power > 1 {
            format!("(exp := {power}) ")
        } else {
            String::new()
        };
        let combination = if combination.is_empty() {
            "0".into()
        } else {
            combination.join(" + ")
        };
        let (quantifier, introduce) = if variables.is_empty() {
            (String::new(), names.join(" "))
        } else {
            (
                format!("∀ {} : ℂ, ", variables.join(" ")),
                [variables, names].concat().join(" "),
            )
        };
        let mut out = format!("have verin_key : {quantifier}{statement}({text} : ℂ) = 0 := by\n");
        if !introduce.is_empty() {
            out.push_str(&format!("  intro {introduce}\n"));
        }
        out.push_str(&format!("  linear_combination {exponent}{combination}\n"));
        out.push_str("have verin_result := verin_key");
        for value in &self.values {
            out.push_str(&format!(" ({value})"));
        }
        for (fact, _) in &used {
            out.push_str(&format!("\n    {}", bridge(&fact.name)));
        }
        out.push('\n');
        Some(out)
    }
}

/// The multipliers of the generators, from those of the basis elements.
fn expressed(
    quotients: &[Q],
    rows: &[Vec<Q>],
    count: usize,
    run: &Run,
) -> Result<Vec<Q>, PolynomialError> {
    let zero = Q::zero(VARIABLES, MonomialOrder::GradedReverseLexicographic);
    let mut result = vec![zero; count];
    for (quotient, row) in quotients.iter().zip(rows) {
        if quotient.is_zero() {
            continue;
        }
        for (total, part) in result.iter_mut().zip(row) {
            *total = total.add(&quotient.multiply(part, run)?, run)?;
        }
    }
    Ok(result)
}

/// `q` in the variables `v0, v1, …`.
pub(super) fn print(q: &Q) -> String {
    print_with(q, |i| format!("v{i}"))
}

fn print_with(q: &Q, name: impl Fn(usize) -> String) -> String {
    if q.is_zero() {
        return "0".into();
    }
    let mut parts = Vec::with_capacity(q.terms().len());
    for (monomial, c) in q.terms() {
        let mut factors = Vec::new();
        if *c != Rational::ONE || monomial.total_degree() == 0 {
            factors.push(if c.is_integer() {
                format!("({})", c.numerator())
            } else {
                format!("({} / {})", c.numerator(), c.denominator())
            });
        }
        for (i, &d) in monomial.exponents().iter().enumerate() {
            match d {
                0 => {}
                1 => factors.push(name(i)),
                _ => factors.push(format!("{} ^ {d}", name(i))),
            }
        }
        parts.push(factors.join(" * "));
    }
    parts.join(" + ")
}

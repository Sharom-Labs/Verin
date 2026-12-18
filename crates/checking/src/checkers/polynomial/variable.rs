//! Polynomials read in a main variable, the other atoms being coefficients,
//! and the shared decision of the operations on them (`pseudo_remainder`,
//! `resultant`, `discriminant`, `subresultants`): exactly over the reference
//! polynomials when the expected results are computable there, otherwise
//! at sample points, where every atom is evaluated and the expected values
//! are computed from the coefficients' values.

use std::cell::RefCell;

use cedar_kernel::{Ctx, Error, ErrorKind, EvidenceLevel, Expr, IdMap, NodeView, Truth};

use super::super::evaluate::Evaluation;
use super::super::gaussian::Gaussian;
use super::super::sampling::{Outcome, Verdict, check_at_points};
use super::arithmetic::Polynomial;
use super::reading::Atoms;
use super::split;

/// The atoms of some expressions and the main variable's index among them.
pub(crate) struct InVariable {
    pub atoms: Atoms,
    pub variable: usize,
    /// Readings already made, by expression.
    read: RefCell<IdMap<Expr, Option<Polynomial>>>,
}

impl InVariable {
    /// `None` when `variable` is not an atom (a sum, a number, `I`).
    pub(crate) fn new(
        ctx: &Ctx<'_>,
        roots: &[Expr],
        variable: Expr,
    ) -> Result<Option<InVariable>, Error> {
        let mut all = roots.to_vec();
        all.push(variable);
        let atoms = Atoms::of(ctx, &all)?;
        // An atom that mentions the variable (`x^5000`) is not a
        // coefficient (B8 in docs/design/checker-extraction.md).
        if atoms.hides(ctx, variable)? {
            return Ok(None);
        }
        Ok(atoms.index_of(variable).map(|variable| InVariable {
            atoms,
            variable,
            read: RefCell::new(IdMap::default()),
        }))
    }

    pub(crate) fn polynomial(&self, ctx: &Ctx<'_>, e: Expr) -> Result<Option<Polynomial>, Error> {
        if let Some(known) = self.read.borrow().get(&e) {
            return Ok(known.clone());
        }
        let polynomial = self.atoms.polynomial(ctx, e)?;
        self.read.borrow_mut().insert(e, polynomial.clone());
        Ok(polynomial)
    }

    pub(crate) fn degree(&self, p: &Polynomial) -> Option<usize> {
        p.degree_in(self.variable)
    }

    /// The coefficients in the main variable, lowest first; empty for zero.
    pub(crate) fn coefficients(&self, p: &Polynomial) -> Vec<Polynomial> {
        p.coefficients_in(self.variable)
    }

    /// `sum of coefficients[k] x^k`.
    pub(crate) fn join(
        &self,
        coefficients: &[Polynomial],
        ctx: &Ctx<'_>,
    ) -> Result<Polynomial, Error> {
        let mut total = Polynomial::constant(self.width(), Gaussian::ZERO);
        for (power, coefficient) in coefficients.iter().enumerate() {
            total = total.add(&coefficient.shift(self.variable, power as u32), ctx)?;
        }
        Ok(total)
    }

    /// Whether an atom with a domain of its own (`log(y)`, not a symbol)
    /// occurs in `e` but cancels out of its reading `read`: `e` is then
    /// undefined where that atom is, which the reading no longer shows
    /// (B11 in docs/design/checker-extraction.md).
    fn cancels_atom(&self, ctx: &Ctx<'_>, e: Expr, read: &Polynomial) -> Result<bool, Error> {
        for &atom in &Atoms::of(ctx, &[e])?.list {
            if matches!(ctx.view(atom)?, NodeView::Symbol(_)) {
                continue;
            }
            let survives = self
                .atoms
                .index_of(atom)
                .and_then(|index| read.degree_in(index))
                .is_some_and(|degree| degree > 0);
            if !survives {
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub(crate) fn width(&self) -> usize {
        self.atoms.list.len()
    }

    /// Whether every atom is a symbol, so that atoms are independent and an
    /// exact disagreement refutes the claim.
    fn only_symbols(&self, ctx: &Ctx<'_>) -> Result<bool, Error> {
        for &atom in &self.atoms.list {
            if !matches!(ctx.view(atom)?, NodeView::Symbol(_)) {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// A claim that results equal expected polynomials in the main variable.
pub(crate) struct Expected<'a> {
    pub reading: &'a InVariable,
    /// The claimed results (each may carry guards).
    pub results: Vec<Expr>,
    /// The inputs' guards: the results must be defined where they hold.
    pub given: Vec<Expr>,
    /// Every expression whose symbols are sampled.
    pub roots: Vec<Expr>,
}

/// Decides the claim: `CedarProved` when the expected polynomials, computed
/// exactly, equal the results' readings and the results keep exactly the
/// inputs' guards; otherwise at sample points, where `at_point` gives the
/// expected values from the atoms' values (`None` skips the point).
pub(crate) fn decide(
    ctx: &Ctx<'_>,
    claim: &Expected<'_>,
    exact: Option<Vec<Polynomial>>,
    mut at_point: impl FnMut(&[Gaussian]) -> Result<Option<Vec<Gaussian>>, Error>,
    describe: impl FnOnce() -> Result<Expr, Error>,
    what: &str,
) -> Result<EvidenceLevel, Error> {
    let reading = claim.reading;
    let mut definitely_wrong = false;
    if let Some(expected) = exact {
        let mut same = expected.len() == claim.results.len();
        let mut guards_kept = true;
        for (&result, expected) in claim.results.iter().zip(&expected) {
            let (value, guards) = split(ctx, result)?;
            guards_kept &= guards.len() <= claim.given.len()
                && guards.iter().all(|guard| claim.given.contains(guard))
                && claim.given.iter().all(|guard| guards.contains(guard));
            match reading.polynomial(ctx, value)? {
                Some(read) if &read == expected && !reading.cancels_atom(ctx, value, &read)? => {}
                Some(read) if &read == expected => same = false,
                Some(_) => {
                    same = false;
                    definitely_wrong = true;
                }
                None => same = false,
            }
        }
        if same && guards_kept {
            return Ok(EvidenceLevel::CedarProved);
        }
        definitely_wrong = (definitely_wrong || expected.len() != claim.results.len())
            && reading.only_symbols(ctx)?;
    }
    let outcome = check_at_points(ctx, &claim.roots, |evaluator| {
        if evaluator.all(&claim.given)? != Truth::True {
            return Ok(Verdict::Skip);
        }
        let mut values = Vec::with_capacity(reading.width());
        for &atom in &reading.atoms.list {
            match evaluator.value(atom)? {
                Evaluation::Value(value) => values.push(value),
                _ => return Ok(Verdict::Skip),
            }
        }
        let Some(expected) = at_point(&values)? else {
            return Ok(Verdict::Skip);
        };
        if expected.len() != claim.results.len() {
            return Ok(Verdict::Fails);
        }
        for (&result, expected) in claim.results.iter().zip(&expected) {
            match evaluator.value(result)? {
                Evaluation::Value(value) if &value == expected => {}
                Evaluation::Value(_) | Evaluation::Undefined => return Ok(Verdict::Fails),
                _ => return Ok(Verdict::Skip),
            }
        }
        Ok(Verdict::Holds)
    })?;
    match outcome {
        Outcome::Level(_) if definitely_wrong => Err(refuted_exactly(describe()?, what)),
        outcome => super::super::finish(ctx, outcome, &claim.roots, describe, what),
    }
}

/// `ClaimRefuted` without a point: the exact computation disagrees.
pub(crate) fn refuted_exactly(claim: Expr, what: &str) -> Error {
    Error::new(
        ErrorKind::ClaimRefuted {
            claim,
            counterexample: None,
        },
        format!("internal error: the checker refuted {what} exactly; please report this bug"),
    )
}

//! Polynomials read in a main variable, the other atoms being coefficients,
//! and the shared decision of the operations on them (`pseudo_remainder`,
//! `resultant`, `discriminant`, `subresultants`): exactly over the reference
//! polynomials when the expected results are computable there, otherwise
//! at sample points, where every atom is evaluated and the expected values
//! are computed from the coefficients' values.

use std::cell::RefCell;

use verin_kernel::{
    Ctx, Error, ErrorKind, EvidenceLevel, Expr, FactBits, IdMap, IdSet, NodeView, Truth,
};

use super::super::evaluate::Evaluation;
use super::super::gaussian::Gaussian;
use super::super::sampling::{Outcome, Verdict, check_at_points};
use super::arithmetic::Polynomial;
use super::nonzero::nonzero_by_value;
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
    /// `None` when `variable` is not an atom (a sum, a number, `I`), or
    /// when an atom may be infinite or need not commute.
    pub(crate) fn new(
        ctx: &Ctx<'_>,
        roots: &[Expr],
        variable: Expr,
    ) -> Result<Option<InVariable>, Error> {
        let mut all = roots.to_vec();
        all.push(variable);
        let atoms = Atoms::of(ctx, &all)?;
        // An atom that mentions the variable (`x^5000`) is not a
        // coefficient (B8 in docs/design/checker-extraction.md). A variable
        // that is not a symbol (`√2`, `sin(y)`) can be related to the
        // coefficients' atoms, so degrees in it are not decided (R1).
        if atoms.hides(ctx, variable)? || !matches!(ctx.view(variable)?, NodeView::Symbol(_)) {
            return Ok(None);
        }
        if !crate::scalars::finite_symbols(ctx, &atoms.list)? {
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

    /// Whether `p`'s degree in the main variable is its degree as a value:
    /// its leading coefficient is nonzero as a value, not only as a
    /// polynomial in atoms that may be related, such as `√2` (R1 in
    /// docs/design/checker-extraction.md). True for zero.
    pub(crate) fn degree_shown(&self, ctx: &Ctx<'_>, p: &Polynomial) -> Result<bool, Error> {
        if self.atoms.only_symbols(ctx)? {
            return Ok(true);
        }
        match self.coefficients(p).pop() {
            Some(lead) => nonzero_by_value(ctx, &self.atoms.list, &lead),
            None => Ok(true),
        }
    }

    /// Whether an atom that can be undefined somewhere, such as `log(y)`,
    /// dropped out of `value`: a result without it is claimed where the
    /// inputs have no value, which comparing polynomials does not show.
    pub(crate) fn loses_domain(&self, ctx: &Ctx<'_>, value: Expr) -> Result<bool, Error> {
        let mut partial = Vec::new();
        for &atom in &self.atoms.list {
            if matches!(ctx.view(atom)?, NodeView::Symbol(_))
                || !ctx.facts(atom)?.bits.contains(FactBits::HAS_PARTIAL)
            {
                continue;
            }
            // A constant such as `√2` is defined once and for all.
            let mut symbols = IdSet::default();
            ctx.collect_free_symbols(atom, &mut symbols)?;
            if !symbols.is_empty() {
                partial.push(atom);
            }
        }
        if partial.is_empty() {
            return Ok(false);
        }
        let kept = Atoms::of(ctx, &[value])?;
        Ok(partial.iter().any(|&atom| kept.index_of(atom).is_none()))
    }

    pub(crate) fn width(&self) -> usize {
        self.atoms.list.len()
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

/// Decides the claim: `VerinProved` when the expected polynomials, computed
/// exactly, equal the results' readings and the results keep exactly the
/// inputs' guards and every atom with a domain; otherwise at sample
/// points, where `at_point` gives the expected values from the atoms'
/// values (`None` skips the point).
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
                && claim.given.iter().all(|guard| guards.contains(guard))
                // A result the checker adds itself is not among the roots
                // and claims nothing about where the inputs are defined.
                && !(claim.roots.contains(&result) && reading.loses_domain(ctx, value)?);
            match reading.polynomial(ctx, value)? {
                Some(read) if &read == expected => {}
                Some(_) => {
                    same = false;
                    definitely_wrong = true;
                }
                None => same = false,
            }
        }
        if same && guards_kept {
            return Ok(EvidenceLevel::VerinProved);
        }
        definitely_wrong = (definitely_wrong || expected.len() != claim.results.len())
            && reading.atoms.only_symbols(ctx)?;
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

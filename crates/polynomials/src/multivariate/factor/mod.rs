//! Factorization over the integers in several variables: square-free
//! decomposition, then contents in a chosen main variable, then Wang's
//! evaluation and Hensel lifting (see [`wang`]). The search is
//! deterministic and every answer multiplies back before it is returned;
//! [`MultivariateIntegerFactorization::check`] repeats that check.

mod diophantine;
mod hensel;
mod leading;
pub(super) mod linear_projection;
mod sparse_diophantine;
mod wang;

use std::cmp::Ordering;

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::variables::{degrees, is_constant, restore_variables, select_variables};
use super::{Monomial, MonomialOrder, MultivariateIntegerPolynomial};
use crate::{
    FactorLayer, FactorProgress, IntegerPolynomial, IrreducibilityEvidence, PolynomialError,
};

/// How the search concluded that a factor is irreducible; not a checked
/// certificate. Each case assumes the factor is primitive (content 1 in
/// every variable), which the factorization guarantees.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MultivariateIrreducibilityEvidence {
    /// Only `variable` occurs; the univariate evidence.
    Univariate {
        variable: usize,
        evidence: IrreducibilityEvidence,
    },
    /// Degree one in `variable` (and primitive in it).
    Linear { variable: usize },
    /// Substituting `point` for the other variables (the entry for
    /// `variable` is unused and zero) keeps the degree in `variable` and
    /// gives an irreducible polynomial (per `evidence`): a proper factor
    /// would give a proper factor of the image.
    Evaluation {
        variable: usize,
        point: Vec<Integer>,
        evidence: IrreducibilityEvidence,
    },
}

/// Signed content and primitive factors with positive leading
/// coefficients, ordered by total degree, then number of terms, then
/// terms.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultivariateIntegerFactorization {
    pub content: Integer,
    pub factors: Vec<(MultivariateIntegerPolynomial, usize)>,
    /// One entry for each factor, in the same order.
    pub evidence: Vec<MultivariateIrreducibilityEvidence>,
}

type Piece = (
    MultivariateIntegerPolynomial,
    MultivariateIrreducibilityEvidence,
);

impl MultivariateIntegerFactorization {
    /// Verify the product against the supplied input, not irreducibility.
    pub fn check(
        &self,
        input: &MultivariateIntegerPolynomial,
        run: &Run,
    ) -> Result<bool, PolynomialError> {
        run.check()?;
        let mut remaining = input.total_degree().unwrap_or(0);
        let mut product = MultivariateIntegerPolynomial::constant(
            input.variable_count(),
            input.order(),
            self.content.clone(),
        );
        for (factor, multiplicity) in &self.factors {
            run.check()?;
            // Reject oversized multiplicities before expanding an untrusted record.
            let degree = factor.total_degree().unwrap_or(0);
            let multiplicity = *multiplicity as u64;
            if degree == 0 || multiplicity == 0 || multiplicity > remaining / degree {
                return Ok(false);
            }
            remaining -= degree * multiplicity;
            if multiplicity > 1 && factor.terms().len() == 1 && factor.terms()[0].1 == Integer::ONE
            {
                product = product.multiply(&factor.power(multiplicity, run)?, run)?;
                continue;
            }
            let mut count = 0;
            while count < multiplicity {
                run.check()?;
                product = product.multiply(factor, run)?;
                count += 1;
            }
        }
        Ok(remaining == 0 && product == *input)
    }
}

impl MultivariateIntegerPolynomial {
    /// Factor into irreducibles over the integers, each listed once with
    /// its multiplicity. Constants, including zero, are their own content
    /// with an empty list.
    pub fn factor(&self, run: &Run) -> Result<MultivariateIntegerFactorization, PolynomialError> {
        self.factor_with_progress(run, None)
    }

    /// Captures the factorization frontier through square-free layers and exact splits.
    #[doc(hidden)]
    pub fn factor_with_progress(
        &self,
        run: &Run,
        progress: Option<&mut Option<FactorProgress<Self>>>,
    ) -> Result<MultivariateIntegerFactorization, PolynomialError> {
        self.factor_observing_lifts(run, progress, || {})
    }

    /// Notify a caller once an exact divisor has been recovered during lifting.
    #[doc(hidden)]
    pub fn factor_observing_lifts(
        &self,
        run: &Run,
        progress: Option<&mut Option<FactorProgress<Self>>>,
        mut notify: impl FnMut(),
    ) -> Result<MultivariateIntegerFactorization, PolynomialError> {
        run.check()?;
        let order = self.order();
        let degree_list = degrees(self);
        let used: Vec<usize> = (0..degree_list.len())
            .filter(|&v| degree_list[v] > 0)
            .collect();
        if used
            .iter()
            .any(|&i| super::prefer_sparse(degree_list[i], self.terms().len()))
            && let Some(shift) = super::gcd::lowest_exponents(self)
        {
            // Remove common powers in one pass, before square-free
            // decomposition can enumerate their multiplicities.
            let lex = self.with_order(MonomialOrder::Lexicographic);
            let reduced = super::gcd::shift(lex, &shift, false)?.with_order(order);
            let mut result = reduced.factor(run)?;
            for (variable, exponent) in shift.into_iter().enumerate() {
                if exponent == 0 {
                    continue;
                }
                let mut powers = vec![0; self.variable_count()];
                powers[variable] = 1;
                let factor = Self::new(
                    self.variable_count(),
                    order,
                    vec![(Monomial::new(powers), Integer::ONE)],
                )?;
                let i = result
                    .factors
                    .partition_point(|(f, _)| compare(f, &factor) == Ordering::Less);
                result.factors.insert(i, (factor, exponent as usize));
                result.evidence.insert(
                    i,
                    MultivariateIrreducibilityEvidence::Univariate {
                        variable,
                        evidence: IrreducibilityEvidence::Linear,
                    },
                );
            }
            if let Some(slot) = progress {
                *slot = Some(FactorProgress {
                    content: result.content.clone(),
                    layers: result
                        .factors
                        .iter()
                        .map(|(factor, multiplicity)| FactorLayer {
                            multiplicity: *multiplicity,
                            factors: vec![factor.clone()],
                            pending: Vec::new(),
                        })
                        .collect(),
                });
            }
            return Ok(result);
        }
        if used.len() == 1 {
            return univariate_factorization(self, used[0], run, progress);
        }
        // A primitive polynomial linear in one variable is irreducible
        // regardless of the degrees of its other variables (Gauss's lemma).
        // With at most three terms, one of the two coefficients is a
        // monomial. Its only possible nonconstant common divisors with the
        // other coefficient are variable powers, so no projection is needed.
        if let Some(variable) = degree_list.iter().position(|&d| d == 1)
            && ((self.terms().len() <= 3 && super::gcd::lowest_exponents(self).is_none())
                || (degree_list
                    .iter()
                    .any(|&d| d as usize >= super::MAX_SLOTS / 8)
                    && is_constant(&self.content_in(variable, run)?)))
        {
            let mut content = self.content(run)?;
            if self.terms()[0].1.is_negative() {
                content = content.negate();
            }
            let factor = super::variables::divide_coefficients(self, &content, run)?;
            if let Some(slot) = progress {
                *slot = Some(FactorProgress {
                    content: content.clone(),
                    layers: vec![FactorLayer {
                        multiplicity: 1,
                        factors: vec![factor.clone()],
                        pending: Vec::new(),
                    }],
                });
            }
            return Ok(MultivariateIntegerFactorization {
                content,
                factors: vec![(factor, 1)],
                evidence: vec![MultivariateIrreducibilityEvidence::Linear { variable }],
            });
        }
        let lexicographic = self.with_order(MonomialOrder::Lexicographic);
        if let Some(factored) = linear_projection::try_split(&lexicographic, order, run)? {
            if let Some(slot) = progress {
                *slot = Some(FactorProgress {
                    content: factored.content.clone(),
                    layers: factored
                        .factors
                        .iter()
                        .map(|(factor, multiplicity)| FactorLayer {
                            multiplicity: *multiplicity,
                            factors: vec![factor.clone()],
                            pending: Vec::new(),
                        })
                        .collect(),
                });
                if factored.factors.len() > 1 {
                    notify();
                    run.check()?;
                }
            }
            return Ok(factored);
        }
        let (mut content, layers) = lexicographic.square_free_decomposition(run)?;
        let mut progress = progress.map(|slot| slot.insert(FactorProgress::new(&content, &layers)));
        let mut entries: Vec<(
            MultivariateIntegerPolynomial,
            usize,
            MultivariateIrreducibilityEvidence,
        )> = Vec::new();
        for (index, (layer, multiplicity)) in layers.into_iter().enumerate() {
            run.check()?;
            let state = progress
                .as_deref_mut()
                .map(|state| &mut state.layers[index]);
            for (factor, evidence) in split(&layer, run, state, &mut notify)? {
                let mut factor = factor.with_order(order);
                if order != MonomialOrder::Lexicographic
                    && factor.leading_term().is_some_and(|(_, c)| c.is_negative())
                {
                    factor = factor.negate();
                    if multiplicity % 2 == 1 {
                        content = content.negate();
                    }
                }
                entries.push((factor, multiplicity, evidence));
            }
        }
        entries.sort_by(|left, right| compare(&left.0, &right.0));
        let mut factors = Vec::with_capacity(entries.len());
        let mut evidence = Vec::with_capacity(entries.len());
        for (factor, multiplicity, entry_evidence) in entries {
            factors.push((factor, multiplicity));
            evidence.push(entry_evidence);
        }
        Ok(MultivariateIntegerFactorization {
            content,
            factors,
            evidence,
        })
    }
}

fn compare(
    left: &MultivariateIntegerPolynomial,
    right: &MultivariateIntegerPolynomial,
) -> Ordering {
    let by_degree = left.total_degree().cmp(&right.total_degree());
    if by_degree != Ordering::Equal {
        return by_degree;
    }
    let by_length = left.terms().len().cmp(&right.terms().len());
    if by_length != Ordering::Equal {
        return by_length;
    }
    let mut index = 0;
    while index < left.terms().len() {
        let (left_monomial, left_coefficient) = &left.terms()[index];
        let (right_monomial, right_coefficient) = &right.terms()[index];
        let by_monomial = left_monomial.compare(right_monomial, left.order());
        if by_monomial != Ordering::Equal {
            return by_monomial;
        }
        if left_coefficient != right_coefficient {
            return if left_coefficient < right_coefficient {
                Ordering::Less
            } else {
                Ordering::Greater
            };
        }
        index += 1;
    }
    Ordering::Equal
}

/// Irreducible factors of a lexicographic, primitive, square-free,
/// nonconstant polynomial with a positive leading coefficient.
type Layer = FactorLayer<MultivariateIntegerPolynomial>;

fn finish(state: Option<&mut Layer>, pieces: &[Piece]) {
    if let Some(state) = state {
        state.pending.pop();
        state
            .factors
            .extend(pieces.iter().map(|(factor, _)| factor.clone()));
    }
}

fn split(
    polynomial: &MultivariateIntegerPolynomial,
    run: &Run,
    mut state: Option<&mut Layer>,
    notify: &mut dyn FnMut(),
) -> Result<Vec<Piece>, PolynomialError> {
    run.check()?;
    let count = polynomial.variable_count();
    let degree_list = degrees(polynomial);
    let mut used = Vec::new();
    let mut index = 0;
    while index < count {
        if degree_list[index] > 0 {
            used.push(index);
        }
        index += 1;
    }
    if used.len() == 1 {
        return univariate(polynomial, used[0], run, state);
    }
    let main = choose_main(polynomial, &used, &degree_list)?;
    let content = polynomial.content_in(main, run)?;
    if !is_constant(&content) {
        let (_, rest, _) = polynomial.gcd(&content, run)?;
        if let Some(state) = &mut state {
            state.pending.pop();
            state.pending.extend([rest.clone(), content.clone()]);
        }
        let mut pieces = split(&content, run, state.as_deref_mut(), notify)?;
        pieces.extend(split(&rest, run, state, notify)?);
        return Ok(pieces);
    }
    if degree_list[main] == 1 {
        let pieces = vec![(
            polynomial.clone(),
            MultivariateIrreducibilityEvidence::Linear { variable: main },
        )];
        finish(state, &pieces);
        return Ok(pieces);
    }
    let mut chosen = vec![main];
    for &variable in &used {
        if variable != main {
            chosen.push(variable);
        }
    }
    let selected = select_variables(polynomial, &chosen)?;
    let mut checkpoint = wang::Checkpoint {
        parts: None,
        notify,
    };
    let result = wang::split(&selected, run, state.as_ref().map(|_| &mut checkpoint));
    if result.is_err()
        && let Some(state) = &mut state
        && let Some(parts) = checkpoint.parts
    {
        state.pending.pop();
        for part in parts {
            state.pending.push(restore_variables(
                &part,
                &chosen,
                count,
                MonomialOrder::Lexicographic,
            )?);
        }
    }
    let result = result?;
    let mut point = vec![Integer::ZERO; count];
    let mut index = 1;
    while index < chosen.len() {
        point[chosen[index]] = result.point[index - 1].clone();
        index += 1;
    }
    let mut pieces = Vec::with_capacity(result.factors.len());
    let mut index = 0;
    while index < result.factors.len() {
        let mut factor = restore_variables(
            &result.factors[index],
            &chosen,
            count,
            MonomialOrder::Lexicographic,
        )?;
        if factor
            .leading_term()
            .is_some_and(|term| term.1.is_negative())
        {
            factor = factor.negate();
        }
        pieces.push((
            factor,
            MultivariateIrreducibilityEvidence::Evaluation {
                variable: main,
                point: point.clone(),
                evidence: result.evidence[index].clone(),
            },
        ));
        index += 1;
    }
    finish(state, &pieces);
    Ok(pieces)
}

/// The main variable: degree one if any (then irreducible once
/// primitive), else an integer leading coefficient (cheap leading
/// coefficients when lifting), then the smallest degree.
fn choose_main(
    polynomial: &MultivariateIntegerPolynomial,
    used: &[usize],
    degree_list: &[u32],
) -> Result<usize, PolynomialError> {
    let mut best = used[0];
    let mut best_key = (u32::MAX, true, u32::MAX);
    for &variable in used {
        let degree = degree_list[variable];
        let constant_lead = lead_is_constant(polynomial, variable, degree);
        let key = (if degree == 1 { 0 } else { 1 }, !constant_lead, degree);
        if key < best_key {
            best_key = key;
            best = variable;
        }
    }
    Ok(best)
}

fn lead_is_constant(
    polynomial: &MultivariateIntegerPolynomial,
    variable: usize,
    degree: u32,
) -> bool {
    let mut count = 0;
    for (monomial, _) in polynomial.terms() {
        if monomial.exponents()[variable] == degree {
            count += 1;
            if monomial.total_degree() != degree as u64 {
                return false;
            }
        }
    }
    count == 1
}

/// The whole factorization of a polynomial in one variable.
fn univariate_factorization(
    polynomial: &MultivariateIntegerPolynomial,
    variable: usize,
    run: &Run,
    progress: Option<&mut Option<FactorProgress<MultivariateIntegerPolynomial>>>,
) -> Result<MultivariateIntegerFactorization, PolynomialError> {
    let count = polynomial.variable_count();
    let order = polynomial.order();
    let input = dense(polynomial, variable)?;
    let factorization = if let Some(progress) = progress {
        let mut dense_state = None;
        let answer = input.factor_with_progress(run, Some(&mut dense_state));
        if let Some(state) = dense_state {
            let layers = state
                .layers
                .into_iter()
                .map(|layer| {
                    let convert = |parts: Vec<IntegerPolynomial>| {
                        parts
                            .into_iter()
                            .map(|p| sparse(&p, count, variable).map(|p| p.with_order(order)))
                            .collect::<Result<Vec<_>, _>>()
                    };
                    Ok(FactorLayer {
                        multiplicity: layer.multiplicity,
                        factors: convert(layer.factors)?,
                        pending: convert(layer.pending)?,
                    })
                })
                .collect::<Result<_, PolynomialError>>()?;
            *progress = Some(FactorProgress {
                content: state.content,
                layers,
            });
        }
        answer?
    } else {
        input.factor(run)?
    };
    let mut factors = Vec::with_capacity(factorization.factors.len());
    let mut evidence = Vec::with_capacity(factorization.factors.len());
    let mut index = 0;
    while index < factorization.factors.len() {
        let (factor, multiplicity) = &factorization.factors[index];
        let sparse = sparse(factor, polynomial.variable_count(), variable)?;
        factors.push((sparse.with_order(polynomial.order()), *multiplicity));
        evidence.push(MultivariateIrreducibilityEvidence::Univariate {
            variable,
            evidence: factorization.evidence[index].clone(),
        });
        index += 1;
    }
    Ok(MultivariateIntegerFactorization {
        content: factorization.content,
        factors,
        evidence,
    })
}

fn dense(
    polynomial: &MultivariateIntegerPolynomial,
    variable: usize,
) -> Result<IntegerPolynomial, PolynomialError> {
    let degree = degrees(polynomial)[variable];
    if degree as usize >= super::MAX_SLOTS {
        return Err(PolynomialError::Undecided);
    }
    let mut coefficients = vec![Integer::ZERO; degree as usize + 1];
    for (monomial, coefficient) in polynomial.terms() {
        coefficients[monomial.exponents()[variable] as usize] = coefficient.clone();
    }
    Ok(IntegerPolynomial::new(coefficients))
}

fn sparse(
    dense: &IntegerPolynomial,
    count: usize,
    variable: usize,
) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
    let mut terms = Vec::with_capacity(dense.coefficients().len());
    let mut power = 0;
    while power < dense.coefficients().len() {
        let coefficient = &dense.coefficients()[power];
        if !coefficient.is_zero() {
            let mut exponents = vec![0; count];
            exponents[variable] = power as u32;
            terms.push((Monomial::new(exponents), coefficient.clone()));
        }
        power += 1;
    }
    MultivariateIntegerPolynomial::new(count, MonomialOrder::Lexicographic, terms)
}

fn univariate(
    polynomial: &MultivariateIntegerPolynomial,
    variable: usize,
    run: &Run,
    mut state: Option<&mut Layer>,
) -> Result<Vec<Piece>, PolynomialError> {
    let mut checkpoint = None;
    let result = univariate_factorization(
        polynomial,
        variable,
        run,
        state.as_ref().map(|_| &mut checkpoint),
    );
    if result.is_err()
        && let Some(state) = &mut state
        && let Some(mut checkpoint) = checkpoint
        && checkpoint.content == Integer::ONE
        && let [layer] = checkpoint.layers.as_mut_slice()
        && layer.multiplicity == 1
    {
        state.pending.pop();
        state.pending.append(&mut layer.pending);
        state.factors.append(&mut layer.factors);
    }
    let factorization = result?;
    let mut pieces = Vec::with_capacity(factorization.factors.len());
    for ((factor, _), evidence) in factorization
        .factors
        .into_iter()
        .zip(factorization.evidence)
    {
        pieces.push((factor, evidence));
    }
    finish(state, &pieces);
    Ok(pieces)
}

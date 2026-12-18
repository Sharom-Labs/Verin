//! Factorization over the integers in several variables: square-free
//! decomposition, then contents in a chosen main variable, then Wang's
//! evaluation and Hensel lifting (see [`wang`]). The search is
//! deterministic and every answer multiplies back before it is returned;
//! [`MultivariateIntegerFactorization::check`] repeats that check.

mod diophantine;
mod hensel;
mod leading;
mod wang;

use std::cmp::Ordering;

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::variables::{degrees, is_constant, restore_variables, select_variables};
use super::{Monomial, MonomialOrder, MultivariateIntegerPolynomial};
use crate::{IntegerPolynomial, IrreducibilityEvidence, PolynomialError};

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

type Progress<'a> = dyn FnMut(MultivariateIntegerPolynomial, MultivariateIntegerPolynomial) + 'a;

impl MultivariateIntegerPolynomial {
    /// Factor into irreducibles over the integers, each listed once with
    /// its multiplicity. Constants, including zero, are their own content
    /// with an empty list.
    pub fn factor(&self, run: &Run) -> Result<MultivariateIntegerFactorization, PolynomialError> {
        self.factor_with_progress(run, None)
    }

    /// Only the univariate path has cheap exact-division snapshots.
    #[doc(hidden)]
    pub fn factor_with_progress(
        &self,
        run: &Run,
        progress: Option<&mut Progress<'_>>,
    ) -> Result<MultivariateIntegerFactorization, PolynomialError> {
        run.check()?;
        let order = self.order();
        let degree_list = degrees(self);
        let used: Vec<usize> = (0..degree_list.len())
            .filter(|&v| degree_list[v] > 0)
            .collect();
        if used.len() == 1 {
            return univariate_factorization(self, used[0], run, progress);
        }
        let lexicographic = self.with_order(MonomialOrder::Lexicographic);
        let (content, layers) = lexicographic.square_free_decomposition(run)?;
        let mut entries: Vec<(
            MultivariateIntegerPolynomial,
            usize,
            MultivariateIrreducibilityEvidence,
        )> = Vec::new();
        for (layer, multiplicity) in layers {
            run.check()?;
            for (factor, evidence) in split(&layer, run)? {
                entries.push((factor.with_order(order), multiplicity, evidence));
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
fn split(
    polynomial: &MultivariateIntegerPolynomial,
    run: &Run,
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
        return univariate(polynomial, used[0], run);
    }
    let main = choose_main(polynomial, &used, &degree_list)?;
    let content = polynomial.content_in(main, run)?;
    if !is_constant(&content) {
        let (_, rest, _) = polynomial.gcd(&content, run)?;
        let mut pieces = split(&content, run)?;
        pieces.extend(split(&rest, run)?);
        return Ok(pieces);
    }
    if degree_list[main] == 1 {
        return Ok(vec![(
            polynomial.clone(),
            MultivariateIrreducibilityEvidence::Linear { variable: main },
        )]);
    }
    let mut chosen = vec![main];
    for &variable in &used {
        if variable != main {
            chosen.push(variable);
        }
    }
    let selected = select_variables(polynomial, &chosen)?;
    let result = wang::split(&selected, run)?;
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
    progress: Option<&mut Progress<'_>>,
) -> Result<MultivariateIntegerFactorization, PolynomialError> {
    let count = polynomial.variable_count();
    let order = polynomial.order();
    let input = dense(polynomial, variable);
    let factorization = if let Some(progress) = progress {
        input.factor_with_progress(
            run,
            Some(&mut |factor, rest| {
                if let (Ok(factor), Ok(rest)) = (
                    sparse(factor, count, variable),
                    sparse(rest, count, variable),
                ) {
                    progress(factor.with_order(order), rest.with_order(order));
                }
            }),
        )?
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

fn dense(polynomial: &MultivariateIntegerPolynomial, variable: usize) -> IntegerPolynomial {
    let degree = degrees(polynomial)[variable] as usize;
    let mut coefficients = vec![Integer::ZERO; degree + 1];
    for (monomial, coefficient) in polynomial.terms() {
        coefficients[monomial.exponents()[variable] as usize] = coefficient.clone();
    }
    IntegerPolynomial::new(coefficients)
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
) -> Result<Vec<Piece>, PolynomialError> {
    let factorization = univariate_factorization(polynomial, variable, run, None)?;
    let mut pieces = Vec::with_capacity(factorization.factors.len());
    for ((factor, _), evidence) in factorization
        .factors
        .into_iter()
        .zip(factorization.evidence)
    {
        pieces.push((factor, evidence));
    }
    Ok(pieces)
}

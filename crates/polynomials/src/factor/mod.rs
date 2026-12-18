//! Univariate factorization over Z and Q. Search is deterministic but not
//! trusted by the product checker. See `docs/design/polynomial-factoring.md`.
mod berlekamp;
mod lift;
mod prime;
mod recombine;

use crate::{IntegerPolynomial, PolynomialError, RationalPolynomial};
use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;

/// How the search concluded irreducibility, not a checked certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IrreducibilityEvidence {
    Linear,
    /// Degree-preserving irreducible reduction.
    Modular {
        prime: u64,
    },
    /// No possible proper factor degree in common across these reductions.
    DegreePatterns {
        primes: Vec<u64>,
    },
    /// No proper subset of these modular factors yields an integral divisor.
    Recombination {
        prime: u64,
        modular_factors: usize,
        degree_primes: Vec<u64>,
    },
}

type Piece = (IntegerPolynomial, IrreducibilityEvidence);

/// Signed content and primitive factors with positive leading coefficient.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntegerFactorization {
    pub content: Integer,
    pub factors: Vec<(IntegerPolynomial, usize)>,
    /// One entry for each factor, in the same order.
    pub evidence: Vec<IrreducibilityEvidence>,
}

/// Leading coefficient and monic factors, ordered as their primitive
/// integer representatives. The evidence concerns those representatives.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RationalFactorization {
    pub content: Rational,
    pub factors: Vec<(RationalPolynomial, usize)>,
    pub evidence: Vec<IrreducibilityEvidence>,
}

impl IntegerFactorization {
    fn insert(
        &mut self,
        piece: Piece,
        multiplicity: usize,
        run: &Run,
    ) -> Result<(), PolynomialError> {
        let (factor, evidence) = piece;
        let mut index = self.factors.len();
        while index > 0 {
            run.check()?;
            let other = &self.factors[index - 1].0;
            if (other.degree(), other.coefficients()) <= (factor.degree(), factor.coefficients()) {
                break;
            }
            index -= 1;
        }
        self.factors.insert(index, (factor, multiplicity));
        self.evidence.insert(index, evidence);
        Ok(())
    }

    /// Verify the product against the supplied input, not irreducibility.
    pub fn check(&self, input: &IntegerPolynomial, run: &Run) -> Result<bool, PolynomialError> {
        run.check()?;
        let mut remaining = input.degree().unwrap_or(0);
        let mut product = IntegerPolynomial::constant(self.content.clone());
        for (factor, multiplicity) in &self.factors {
            run.check()?;
            // Reject oversized multiplicities before expanding an untrusted record.
            let degree = factor.degree().unwrap_or(0);
            if degree == 0 || *multiplicity == 0 || *multiplicity > remaining / degree {
                return Ok(false);
            }
            remaining -= degree * multiplicity;
            for _ in 0..*multiplicity {
                run.check()?;
                product = product.multiply(factor, run)?;
            }
        }
        Ok(remaining == 0 && product == *input)
    }
}

type Progress<'a> = dyn FnMut(&IntegerPolynomial, &IntegerPolynomial) + 'a;

impl IntegerPolynomial {
    /// Factor in Z[x], listing each positive-degree irreducible once, by
    /// increasing degree then lexicographic coefficients (constant first).
    /// Constants, including zero, are their own content with an empty list.
    pub fn factor(&self, run: &Run) -> Result<IntegerFactorization, PolynomialError> {
        self.factor_with_progress(run, None)
    }

    /// Progress for a primitive, square-free polynomial: each exact divisor
    /// removed and the quotient remaining. No claim about a stopped search.
    #[doc(hidden)]
    pub fn factor_with_progress(
        &self,
        run: &Run,
        progress: Option<&mut Progress<'_>>,
    ) -> Result<IntegerFactorization, PolynomialError> {
        run.check()?;
        let (content, layers) = self.square_free_decomposition(run)?;
        let mut progress = if content == Integer::ONE && layers.len() == 1 && layers[0].1 == 1 {
            progress
        } else {
            None
        };
        let mut result = IntegerFactorization {
            content,
            factors: Vec::new(),
            evidence: Vec::new(),
        };
        for (mut layer, multiplicity) in layers {
            run.check()?;
            if layer.coefficient(0).is_zero() {
                let variable = Self::variable();
                layer = layer.divide_exact(&variable, run)?;
                if let Some(progress) = progress.as_deref_mut() {
                    progress(&variable, &layer);
                }
                result.insert(
                    (variable, IrreducibilityEvidence::Linear),
                    multiplicity,
                    run,
                )?;
            }
            match layer.degree() {
                None | Some(0) => (),
                Some(1) => {
                    result.insert((layer, IrreducibilityEvidence::Linear), multiplicity, run)?
                }
                _ => {
                    let callback = progress
                        .as_mut()
                        .map(|callback| &mut **callback as &mut Progress<'_>);
                    for piece in recombine::split(layer, run, callback)? {
                        run.check()?;
                        result.insert(piece, multiplicity, run)?;
                    }
                }
            }
        }
        Ok(result)
    }
}

impl RationalPolynomial {
    /// Factor in Q[x] via Gauss's lemma, with the same normalization as
    /// [`Self::square_free_decomposition`]. Constants include zero.
    pub fn factor(&self, run: &Run) -> Result<RationalFactorization, PolynomialError> {
        run.check()?;
        let (_, primitive) = self.content_and_primitive_part(run)?;
        let integer = primitive.factor(run)?;
        let mut factors = Vec::with_capacity(integer.factors.len());
        for (factor, multiplicity) in integer.factors {
            run.check()?;
            let monic = Self::from_integer_polynomial(&factor).make_monic(run)?;
            factors.push((monic, multiplicity));
        }
        Ok(RationalFactorization {
            content: self.leading_coefficient(),
            factors,
            evidence: integer.evidence,
        })
    }
}

impl RationalFactorization {
    /// Verify the product against the supplied input, not irreducibility.
    pub fn check(&self, input: &RationalPolynomial, run: &Run) -> Result<bool, PolynomialError> {
        run.check()?;
        let mut remaining = input.degree().unwrap_or(0);
        let mut product = RationalPolynomial::constant(self.content.clone());
        for (factor, multiplicity) in &self.factors {
            run.check()?;
            // Reject oversized multiplicities before expanding an untrusted record.
            let degree = factor.degree().unwrap_or(0);
            if degree == 0 || *multiplicity == 0 || *multiplicity > remaining / degree {
                return Ok(false);
            }
            remaining -= degree * multiplicity;
            for _ in 0..*multiplicity {
                run.check()?;
                product = product.multiply(factor, run)?;
            }
        }
        Ok(remaining == 0 && product == *input)
    }
}

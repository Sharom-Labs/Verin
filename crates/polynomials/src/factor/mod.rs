//! Univariate factorization over Z and Q. Search is deterministic but not
//! trusted by the product checker. See `docs/design/polynomial-factoring.md`.
mod berlekamp;
mod binomial;
mod composition;
mod eisenstein;
mod lift;
mod prime;
mod recombine;

use crate::{IntegerPolynomial, ModularPolynomial, PolynomialError, RationalPolynomial};
use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;

/// How the search concluded irreducibility, not a checked certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IrreducibilityEvidence {
    Linear,
    /// Eisenstein after substituting x + shift, optionally in the reciprocal polynomial.
    Eisenstein {
        prime: u64,
        shift: u64,
        reversed: bool,
    },
    /// Capelli's irreducibility criterion for a binomial over Q.
    Binomial,
    /// The irreducible polynomial for the primitive roots of unity of this order.
    Cyclotomic {
        index: usize,
    },
    /// Degree-preserving irreducible reduction.
    Modular {
        prime: u64,
    },
    /// No possible proper factor degree in common across these reductions.
    DegreePatterns {
        primes: Vec<u64>,
    },
    /// For an irreducible `g`, the polynomial `g(x²)` is irreducible
    /// because `g` has a simple nonzero nonsquare root modulo `prime`.
    QuadraticComposition {
        prime: u64,
        root: u64,
        base: Box<IrreducibilityEvidence>,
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

/// Exact decomposition published at completed steps of a bounded factorization.
/// Each layer contributes `(product(factors) * product(pending))^multiplicity`.
#[doc(hidden)]
pub struct FactorProgress<P> {
    pub content: Integer,
    pub layers: Vec<FactorLayer<P>>,
}

#[doc(hidden)]
pub struct FactorLayer<P> {
    pub multiplicity: usize,
    pub factors: Vec<P>,
    pub pending: Vec<P>,
}

impl<P: Clone> FactorProgress<P> {
    pub(crate) fn new(content: &Integer, layers: &[(P, usize)]) -> Self {
        Self {
            content: content.clone(),
            layers: layers
                .iter()
                .map(|(p, m)| FactorLayer {
                    multiplicity: *m,
                    factors: Vec::new(),
                    pending: vec![p.clone()],
                })
                .collect(),
        }
    }
}

type Progress<'a> =
    dyn FnMut(&IntegerPolynomial, &IntegerPolynomial) -> Result<(), PolynomialError> + 'a;

impl IntegerPolynomial {
    /// Factor in Z[x], listing each positive-degree irreducible once, by
    /// increasing degree then lexicographic coefficients (constant first).
    /// Constants, including zero, are their own content with an empty list.
    pub fn factor(&self, run: &Run) -> Result<IntegerFactorization, PolynomialError> {
        self.factor_with_progress(run, None)
    }

    /// Capture exact factors and the unresolved parts of each square-free layer.
    #[doc(hidden)]
    pub fn factor_with_progress(
        &self,
        run: &Run,
        progress: Option<&mut Option<FactorProgress<Self>>>,
    ) -> Result<IntegerFactorization, PolynomialError> {
        self.factor_observing(run, progress, None)
    }

    /// Capture the frontier and notify the caller on each discovered divisor.
    #[doc(hidden)]
    pub fn factor_observing(
        &self,
        run: &Run,
        progress: Option<&mut Option<FactorProgress<Self>>>,
        mut observe: Option<&mut dyn FnMut()>,
    ) -> Result<IntegerFactorization, PolynomialError> {
        run.check()?;
        let mut first = None;
        let mut shortcut = None;
        // A successful shortcut also proves the primitive input square-free.
        // Try it before Yun so sparse high-degree inputs need no dense GCD.
        // Only the small-prime square-free witness has a degree ceiling.
        let has_zero_root = self.coefficient(0).is_zero();
        let early_layer = if self
            .degree()
            .is_some_and(|degree| degree >= 64 || (degree >= 2 && !has_zero_root))
        {
            let mut content = self.content(run)?;
            if self.leading_coefficient().is_negative() {
                content = content.negate();
            }
            let primitive = self.divide_coefficients(&content, run)?;
            shortcut = recombine::shortcut(&primitive, run)?;
            if shortcut.is_some() {
                Some((content, vec![(primitive, 1)]))
            } else if primitive.coefficients().len() <= 4096 {
                first = prime::early_image(&primitive, run)?;
                first.as_ref().map(|_| (content, vec![(primitive, 1)]))
            } else {
                None
            }
        } else {
            None
        };
        let whole_layer = early_layer.is_some() && !has_zero_root;
        let (content, layers) = match early_layer {
            Some(layers) => layers,
            None => self.square_free_decomposition(run)?,
        };
        let mut progress = progress.map(|slot| slot.insert(FactorProgress::new(&content, &layers)));
        let mut result = IntegerFactorization {
            content,
            factors: Vec::new(),
            evidence: Vec::new(),
        };
        for (index, (mut layer, multiplicity)) in layers.into_iter().enumerate() {
            run.check()?;
            let mut state = progress
                .as_deref_mut()
                .map(|progress| &mut progress.layers[index]);
            let progress_checkpoint = state.is_some() || observe.is_some();
            let mut update =
                |state: &mut Option<&mut FactorLayer<Self>>, factor: &Self, rest: &Self| {
                    if let Some(state) = state {
                        state.factors.push(factor.clone());
                        state.pending.clear();
                        if rest.degree().is_some_and(|degree| degree > 0) {
                            state.pending.push(rest.clone());
                        }
                    }
                    if let Some(observe) = observe.as_deref_mut() {
                        observe();
                    }
                };
            if layer.coefficient(0).is_zero() {
                let variable = Self::variable();
                layer = layer.divide_exact(&variable, run)?;
                if let Some(image) = first.take() {
                    // A square-free image has the same simple factor x.
                    // Reuse its quotient as the image of the remainder.
                    let x = ModularPolynomial::variable(image.modulus());
                    first = Some(image.divide_exact(&x, run)?);
                }
                update(&mut state, &variable, &layer);
                result.insert(
                    (variable, IrreducibilityEvidence::Linear),
                    multiplicity,
                    run,
                )?;
            }
            match layer.degree() {
                None | Some(0) => (),
                Some(1) => {
                    if let Some(state) = state {
                        state.factors.push(layer.clone());
                        state.pending.clear();
                    }
                    result.insert((layer, IrreducibilityEvidence::Linear), multiplicity, run)?
                }
                _ => {
                    let mut callback = |factor: &Self, rest: &Self| {
                        update(&mut state, factor, rest);
                        Ok(())
                    };
                    let callback =
                        progress_checkpoint.then_some(&mut callback as &mut Progress<'_>);
                    let answer = if whole_layer {
                        shortcut.take()
                    } else {
                        recombine::shortcut(&layer, run)?
                    };
                    let pieces = match answer {
                        Some(answer) => recombine::finish_shortcut(layer, answer, run, callback)?,
                        None => recombine::split(layer, first.take(), run, callback)?,
                    };
                    if let Some(state) = state {
                        // Recombination already reported every factor except
                        // the final quotient (or an irreducible input).
                        if let Some((factor, _)) = pieces.last() {
                            state.factors.push(factor.clone());
                        }
                        state.pending.clear();
                    }
                    for piece in pieces {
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

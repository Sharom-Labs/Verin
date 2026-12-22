//! Exact spectra of rational matrices. Rank and chain computations take
//! place over a factor's residue field before selecting an embedding.

mod chains;
mod field;

use std::sync::{Arc, Mutex};

use verin_algebraic_numbers::{embedding, factor_coefficients};
use verin_kernel::{Ctx, Error, ErrorKind, Expr, Rational};
use verin_polynomials::{IntegerPolynomial, RationalPolynomial};

use self::chains::{Chain, jordan_chains, shifted};
use self::field::{Field, Scalar};
use crate::exact::rational::{RationalMatrix, characteristic, modular_reduction};

pub(super) struct Factor {
    pub(super) polynomial: IntegerPolynomial,
    pub(super) multiplicity: usize,
    embeddings: Mutex<Vec<Option<Expr>>>,
}

impl Factor {
    pub(super) fn degree(&self) -> usize {
        self.polynomial.degree().unwrap_or(0)
    }

    pub(super) fn eigenvalue(&self, ctx: &Ctx<'_>, index: usize) -> Result<Expr, Error> {
        let get = || self.embeddings.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(value) = get().get(index).copied().flatten() {
            return Ok(value);
        }
        let value = embedding(ctx, &self.polynomial, index)?;
        let mut embeddings = get();
        let slot = embeddings.get_mut(index).ok_or_else(inconsistent)?;
        Ok(*slot.get_or_insert(value))
    }

    /// Orthogonal basis of a real symmetric matrix's eigenspace over
    /// the factor field, before embedding or taking square roots.
    pub(super) fn orthogonal_axes(
        &self,
        ctx: &Ctx<'_>,
        matrix: &RationalMatrix,
    ) -> Result<Vec<(Vec<Scalar>, Scalar)>, Error> {
        let modulus = RationalPolynomial::from_integer_polynomial(&self.polynomial);
        // A simple rational eigenvalue has a one-dimensional eigenspace.
        // Try to reconstruct its axis from a word-size image before the
        // general residue-field elimination. The exact residual must vanish.
        if self.degree() == 1 && self.multiplicity == 1 && matrix.rows >= 4 {
            let run = ctx.run();
            let root = modulus
                .coefficient(0)
                .negate()
                .divide(&modulus.coefficient(1), run)?;
            let mut shift = matrix.clone();
            for i in 0..matrix.rows {
                shift.set(i, i, matrix.get(i, i).subtract(&root, run)?);
            }
            if let Some(direction) = modular_reduction::try_simple_kernel(&shift, run)? {
                let mut norm = Rational::ZERO;
                for entry in &direction {
                    norm = norm.add(&entry.multiply(entry, run)?, run)?;
                }
                let axis = direction.into_iter().map(Scalar::constant).collect();
                return Ok(vec![(axis, Scalar::constant(norm))]);
            }
        }
        let field = Field::new(&modulus, ctx.run());
        let vectors = field.kernel(&shifted(matrix, &field)?, matrix.rows)?;
        if vectors.len() != self.multiplicity {
            return Err(inconsistent());
        }
        let dot = |a: &[Scalar], b: &[Scalar]| -> Result<Scalar, Error> {
            let mut sum = Scalar::zero();
            for (x, y) in a.iter().zip(b) {
                if !x.is_zero() && !y.is_zero() {
                    sum = sum.add(&field.multiply(x, y)?, ctx.run())?;
                }
            }
            Ok(sum)
        };
        let mut basis: Vec<(Vec<Scalar>, Scalar)> = Vec::with_capacity(vectors.len());
        for mut v in vectors {
            ctx.check()?;
            for (u, norm) in &basis {
                let projection = dot(&v, u)?;
                if projection.is_zero() {
                    continue;
                }
                let projection = field.multiply(&projection, &field.inverse(norm)?)?;
                for (x, y) in v.iter_mut().zip(u) {
                    *x = x.subtract(&field.multiply(&projection, y)?, ctx.run())?;
                }
            }
            let norm = dot(&v, &v)?;
            if norm.is_zero() {
                return Err(inconsistent());
            }
            basis.push((v, norm));
        }
        Ok(basis)
    }

    pub(super) fn chains(
        &self,
        ctx: &Ctx<'_>,
        matrix: &RationalMatrix,
        jordan: bool,
    ) -> Result<Vec<Chain>, Error> {
        let modulus = RationalPolynomial::from_integer_polynomial(&self.polynomial);
        let field = Field::new(&modulus, ctx.run());
        let shift = shifted(matrix, &field)?;
        let kernel = field.kernel(&shift, matrix.rows)?;
        if kernel.is_empty() || kernel.len() > self.multiplicity {
            return Err(inconsistent());
        }
        let chains = if jordan {
            jordan_chains(&field, &shift, self.multiplicity, kernel)?
        } else {
            kernel.into_iter().map(|column| vec![column]).collect()
        };
        for chain in &chains {
            let mut previous: Option<&[Scalar]> = None;
            for vector in chain {
                let product = field.apply(&shift, vector)?;
                if !previous.map_or_else(|| product.iter().all(Scalar::is_zero), |p| p == product) {
                    return Err(inconsistent());
                }
                previous = Some(vector);
            }
        }
        Ok(chains)
    }
}

pub(super) struct Spectrum {
    pub(super) matrix: RationalMatrix,
    pub(super) factors: Vec<Factor>,
}

impl Spectrum {
    pub(super) fn new(ctx: &Ctx<'_>, matrix: RationalMatrix) -> Result<Self, Error> {
        let mut coefficients = characteristic::coefficients(&matrix, ctx.run())?;
        coefficients.reverse();
        let factors: Vec<_> = factor_coefficients(ctx, &coefficients)?
            .into_iter()
            .map(|(polynomial, multiplicity)| Factor {
                embeddings: Mutex::new(vec![None; polynomial.degree().unwrap_or(0)]),
                polynomial,
                multiplicity,
            })
            .collect();
        if factors
            .iter()
            .map(|f| f.degree() * f.multiplicity)
            .sum::<usize>()
            != matrix.rows
        {
            return Err(inconsistent());
        }
        Ok(Self { matrix, factors })
    }
}

/// The memo's owner is the interned matrix, not the ordinary evictable
/// result cache and not a particular ordered or filtered spectrum view.
#[derive(Default)]
pub(super) struct SpectrumMemo(Mutex<Option<Arc<Spectrum>>>);

impl SpectrumMemo {
    pub(super) fn get(
        &self,
        ctx: &Ctx<'_>,
        matrix: impl FnOnce() -> Result<RationalMatrix, Error>,
    ) -> Result<Arc<Spectrum>, Error> {
        if let Some(existing) = self.0.lock().unwrap_or_else(|e| e.into_inner()).as_ref() {
            return Ok(Arc::clone(existing));
        }
        // Don't hold the lock during an interruptible computation, and
        // never memoize an interrupted or incomplete result.
        let value = Arc::new(Spectrum::new(ctx, matrix()?)?);
        let mut memo = self.0.lock().unwrap_or_else(|e| e.into_inner());
        Ok(Arc::clone(memo.get_or_insert(value)))
    }
}

pub(super) fn evaluate(ctx: &Ctx<'_>, polynomial: &Scalar, root: Expr) -> Result<Expr, Error> {
    let mut result = ctx.rational(Rational::ZERO)?;
    for coefficient in polynomial.coefficients().iter().rev() {
        result = ctx.add(
            ctx.multiply(result, root)?,
            ctx.rational(coefficient.clone())?,
        )?;
    }
    Ok(result)
}

fn inconsistent() -> Error {
    Error::new(
        ErrorKind::Internal,
        "inconsistent characteristic factorization",
    )
}

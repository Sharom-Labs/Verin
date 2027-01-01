//! Superelliptic fields `K(x, z)`, `zⁿ = c Π g_r^r`, whose integral basis is
//! known: the `bⱼ = zʲ / Π g_r^⌊r j/n⌋`.

use crate::derivation::{BasisDerivatives, Derivation};
use crate::error::{Error, Result};
use crate::field::Field;
use crate::function_field::FunctionField;
use crate::polynomial::{self, Polynomial};

/// `zⁿ = constant · Π g^r` over the pairs `(r, g)` of `factors`:
/// `0 < r < n`, each `r` once, each `g` monic, square-free, not constant,
/// and without a common factor with the others.
#[derive(Clone, Debug)]
pub struct Superelliptic<E> {
    pub degree: usize,
    pub constant: E,
    pub factors: Vec<(usize, Polynomial<E>)>,
}

pub(crate) fn greatest_common_divisor(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

impl<E: Clone + PartialEq + std::fmt::Debug> Superelliptic<E> {
    /// The greatest common divisor of `n` and the exponents. The equation
    /// is irreducible over the algebraic closure of `K` exactly when this
    /// is 1: over a field with all roots of unity, `zⁿ − f` is irreducible
    /// unless `f` is a `d`-th power for a divisor `d > 1` of `n` (Kummer),
    /// and over `K̄(x)` that is a statement about the exponents.
    pub fn common_exponent(&self) -> usize {
        self.factors.iter().fold(self.degree, |common, (r, _)| {
            greatest_common_divisor(common, *r)
        })
    }

    /// `Σ r deg g_r`, the degree of the radicand.
    pub fn radicand_degree(&self) -> usize {
        self.factors
            .iter()
            .map(|(r, g)| r * g.degree_or_zero())
            .sum()
    }

    /// The field with its basis, and the derivatives of the basis under an
    /// extension of `derivation` (the only one there is).
    ///
    /// Two conditions: [`Self::common_exponent`] is 1, and `n` divides the
    /// degree of the radicand, which makes `x = ∞` unramified.
    ///
    /// Why this is an integral basis: with the `n`-th roots of unity
    /// adjoined, which changes no order at a place of `K[x]`, the maps
    /// `z ↦ ζ z` split an integral element into integral parts `cⱼ zʲ`, as
    /// `n` is invertible; and `cⱼ zʲ` is integral at a root of `g_r` exactly
    /// when `n ord(cⱼ) + r j ≥ 0`. The same argument at infinity gives the
    /// `δⱼ = j deg(f)/n − Σ ⌊r j/n⌋ deg g_r`. It holds in every
    /// characteristic that does not divide `n`.
    pub fn function_field<K: Field<Element = E>>(
        &self,
        k: &K,
        derivation: &impl Derivation<K>,
    ) -> Result<(FunctionField<K>, BasisDerivatives<E>)> {
        let n = self.degree;
        if n == 0
            || self.common_exponent() != 1
            || !self.radicand_degree().is_multiple_of(n)
            || self.factors.iter().any(|&(r, _)| r == 0 || r >= n)
            || k.is_zero(&self.constant)
        {
            return Err(Error::InvalidInput(
                "a superelliptic equation is not in normal form",
            ));
        }
        let floor = |r: usize, j: usize| r * j / n;
        let mut products = Vec::with_capacity(n);
        for i in 0..n {
            let mut row = Vec::with_capacity(n);
            for j in 0..n {
                // z^(i+j) = z^index · (c Π g^r)^wraps.
                let (index, wraps) = ((i + j) % n, (i + j) / n);
                let mut value = Polynomial::one(k);
                for (r, g) in &self.factors {
                    // Not negative: ⌊a⌋ + ⌊b⌋ ≤ ⌊a + b⌋.
                    let exponent = r * wraps + floor(*r, index) - floor(*r, i) - floor(*r, j);
                    value = polynomial::multiply(k, &value, &polynomial::power(k, g, exponent)?)?;
                }
                if wraps == 1 {
                    value = polynomial::scale(k, &value, &self.constant)?;
                }
                let mut coordinates = vec![Polynomial::zero(); n];
                coordinates[index] = value;
                row.push(coordinates);
            }
            products.push(row);
        }
        let slope = self.radicand_degree() / n;
        let degrees = (0..n)
            .map(|j| {
                let cleared: usize = self
                    .factors
                    .iter()
                    .map(|(r, g)| floor(*r, j) * g.degree_or_zero())
                    .sum();
                (j * slope) as i64 - cleared as i64
            })
            .collect();
        Ok((
            FunctionField::new(k.clone(), products, degrees)?,
            self.derivatives(k, derivation)?,
        ))
    }

    /// `D bⱼ / bⱼ = (j/n) D c/c + Σ ((r j mod n)/n) D g_r/g_r`.
    fn derivatives<K: Field<Element = E>>(
        &self,
        k: &K,
        derivation: &impl Derivation<K>,
    ) -> Result<BasisDerivatives<E>> {
        let n = self.degree;
        let integer = |value: usize| {
            k.integer(i64::try_from(value).map_err(|_| Error::Internal("an exponent overflowed"))?)
        };
        let part = k.inverse(&integer(n)?)?;
        let mut denominator = Polynomial::one(k);
        for (_, g) in &self.factors {
            denominator = polynomial::multiply(k, &denominator, g)?;
        }
        let of_constant = polynomial::scale(
            k,
            &derivation.apply(k, &Polynomial::constant(k, self.constant.clone()))?,
            &k.inverse(&self.constant)?,
        )?;
        let of_constant = polynomial::multiply(k, &of_constant, &denominator)?;
        let mut of_factors = Vec::with_capacity(self.factors.len());
        for (r, g) in &self.factors {
            let others = polynomial::divide_exact(k, &denominator, g)?;
            let logarithmic = polynomial::multiply(k, &derivation.apply(k, g)?, &others)?;
            of_factors.push((*r, logarithmic));
        }
        let mut numerators = Vec::with_capacity(n);
        for j in 0..n {
            let mut value = polynomial::scale(k, &of_constant, &integer(j)?)?;
            for (r, logarithmic) in &of_factors {
                let term = polynomial::scale(k, logarithmic, &integer(r * j % n)?)?;
                value = polynomial::add(k, &value, &term)?;
            }
            let mut coordinates = vec![Polynomial::zero(); n];
            coordinates[j] = polynomial::scale(k, &value, &part)?;
            numerators.push(coordinates);
        }
        Ok(BasisDerivatives::new(numerators, denominator))
    }
}

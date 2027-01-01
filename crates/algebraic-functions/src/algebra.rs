//! The algebra `K(x)[y₁, …, y_r]` of algebraic functions given one after
//! the other, each by a monic equation over the ones before it, in the basis
//! of the monomials.
//!
//! This is the input's own description of the functions. It needs no
//! integral basis, so the check of an integral uses it too.

use crate::error::{Error, Result};
use crate::field::Field;
use crate::fraction::Fraction;
use crate::linear;
use crate::polynomial::{self, Polynomial};

/// One more algebraic function `y` over the algebra so far, which has
/// dimension `m` and the monomials `e₀ = 1, …, e_(m−1)`:
/// `y^degree = Σ power[i + m j] eᵢ yʲ`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Extension<E> {
    pub degree: usize,
    /// `m · degree` many.
    pub power: Vec<Fraction<E>>,
}

impl<E: Clone + PartialEq + std::fmt::Debug> Extension<E> {
    /// A root: `y^degree = radicand`, the radicand given by its coordinates
    /// in the algebra so far.
    pub fn root<K: Field<Element = E>>(k: &K, degree: usize, radicand: Vec<Fraction<E>>) -> Self {
        let length = radicand.len() * degree;
        let mut power = radicand;
        power.resize(length, Fraction::zero(k));
        Extension { degree, power }
    }
}

/// The coordinates of an element in the basis of monomials. The monomial
/// `Π yᵢ^(eᵢ)` has the index `Σ eᵢ Π_(l<i) degree(y_l)`.
pub type MonomialCoordinates<E> = Vec<Fraction<E>>;

#[derive(Clone, Debug)]
pub struct Algebra<E> {
    /// `products[i][j]`: the product of the monomials `i` and `j`.
    products: Vec<Vec<MonomialCoordinates<E>>>,
    /// The derivatives of the monomials.
    derivatives: Vec<MonomialCoordinates<E>>,
}

impl<E: Clone + PartialEq + std::fmt::Debug> Algebra<E> {
    /// [`Error::InvalidInput`] when an equation has a repeated root or the
    /// wrong number of coefficients.
    pub fn new<K: Field<Element = E>>(k: &K, extensions: &[Extension<E>]) -> Result<Self> {
        let mut algebra = Algebra {
            products: vec![vec![vec![one(k)]]],
            derivatives: vec![vec![Fraction::zero(k)]],
        };
        for extension in extensions {
            algebra = algebra.extended(k, extension)?;
        }
        Ok(algebra)
    }

    pub fn dimension(&self) -> usize {
        self.products.len()
    }

    pub(crate) fn products(&self) -> &[Vec<MonomialCoordinates<E>>] {
        &self.products
    }

    pub(crate) fn derivatives(&self) -> &[MonomialCoordinates<E>] {
        &self.derivatives
    }

    pub fn zero<K: Field<Element = E>>(&self, k: &K) -> MonomialCoordinates<E> {
        vec![Fraction::zero(k); self.dimension()]
    }

    /// The monomial with index `i`.
    pub fn monomial<K: Field<Element = E>>(&self, k: &K, i: usize) -> MonomialCoordinates<E> {
        let mut coordinates = self.zero(k);
        coordinates[i] = one(k);
        coordinates
    }

    pub fn multiply<K: Field<Element = E>>(
        &self,
        k: &K,
        a: &[Fraction<E>],
        b: &[Fraction<E>],
    ) -> Result<MonomialCoordinates<E>> {
        let mut result = self.zero(k);
        for (x, row) in a.iter().zip(&self.products) {
            for (y, product) in b.iter().zip(row) {
                if x.is_zero() || y.is_zero() {
                    continue;
                }
                let coefficient = x.multiply(y, k)?;
                add_multiple(k, &mut result, &coefficient, product)?;
            }
        }
        Ok(result)
    }

    pub fn derivative<K: Field<Element = E>>(
        &self,
        k: &K,
        a: &[Fraction<E>],
    ) -> Result<MonomialCoordinates<E>> {
        let mut result = Vec::with_capacity(a.len());
        for c in a {
            result.push(c.derivative(k)?);
        }
        for (c, of_monomial) in a.iter().zip(&self.derivatives) {
            add_multiple(k, &mut result, c, of_monomial)?;
        }
        Ok(result)
    }

    /// The inverse; `None` for zero and for a zero divisor.
    pub fn inverse<K: Field<Element = E>>(
        &self,
        k: &K,
        a: &[Fraction<E>],
    ) -> Result<Option<MonomialCoordinates<E>>> {
        solve(k, &self.multiplication_rows(k, a)?, &self.monomial(k, 0))
    }

    /// The matrix of `v ↦ a v`, by rows.
    fn multiplication_rows<K: Field<Element = E>>(
        &self,
        k: &K,
        a: &[Fraction<E>],
    ) -> Result<Vec<Vec<Fraction<E>>>> {
        let mut rows = vec![Vec::with_capacity(self.dimension()); self.dimension()];
        for j in 0..self.dimension() {
            let image = self.multiply(k, a, &self.monomial(k, j))?;
            for (row, entry) in rows.iter_mut().zip(image) {
                row.push(entry);
            }
        }
        Ok(rows)
    }

    /// The trace over `K(x)`: for a field, the sum over its embeddings.
    pub fn trace<K: Field<Element = E>>(&self, k: &K, a: &[Fraction<E>]) -> Result<Fraction<E>> {
        let mut trace = Fraction::zero(k);
        for (c, row) in a.iter().zip(&self.products) {
            if c.is_zero() {
                continue;
            }
            for (index, product) in row.iter().enumerate() {
                trace = trace.add(&c.multiply(&product[index], k)?, k)?;
            }
        }
        Ok(trace)
    }

    /// The norm over `K(x)`, up to sign: zero exactly for zero and the zero
    /// divisors.
    pub(crate) fn norm<K: Field<Element = E>>(
        &self,
        k: &K,
        a: &[Fraction<E>],
    ) -> Result<Fraction<E>> {
        let mut cleared = Vec::with_capacity(self.dimension());
        let mut below = Polynomial::one(k);
        for row in self.multiplication_rows(k, a)? {
            let (numerators, common) = over_common_denominator(k, &row)?;
            cleared.push(numerators);
            below = polynomial::multiply(k, &below, &common)?;
        }
        Fraction::new(k, linear::determinant(k, &cleared)?, below)
    }

    /// The same algebra over a larger field of constants.
    pub(crate) fn with_constants<L: Field>(
        &self,
        embed: &impl Fn(&Fraction<E>) -> Result<Fraction<L::Element>>,
    ) -> Result<Algebra<L::Element>> {
        let all = |coordinates: &MonomialCoordinates<E>| {
            coordinates
                .iter()
                .map(embed)
                .collect::<Result<MonomialCoordinates<L::Element>>>()
        };
        let mut products = Vec::with_capacity(self.dimension());
        for row in &self.products {
            products.push(row.iter().map(all).collect::<Result<Vec<_>>>()?);
        }
        Ok(Algebra {
            products,
            derivatives: self.derivatives.iter().map(all).collect::<Result<_>>()?,
        })
    }

    fn extended<K: Field<Element = E>>(&self, k: &K, next: &Extension<E>) -> Result<Self> {
        let below = self.dimension();
        let degree = next.degree;
        let dimension = below * degree;
        if degree == 0 || next.power.len() != dimension {
            return Err(Error::InvalidInput("an algebraic equation is malformed"));
        }
        // y^0, …, y^(2 degree − 2).
        let mut powers: Vec<MonomialCoordinates<E>> = Vec::with_capacity(2 * degree);
        for j in 0..degree {
            let mut coordinates = vec![Fraction::zero(k); dimension];
            coordinates[below * j] = one(k);
            powers.push(coordinates);
        }
        for j in degree..2 * degree - 1 {
            // y times the last power: its leading coefficient meets y^degree.
            let (rest, lead) = powers[j - 1].split_at(below * (degree - 1));
            let mut coordinates = vec![Fraction::zero(k); below];
            coordinates.extend_from_slice(rest);
            let wrapped = self.multiply_each(k, lead, &next.power)?;
            add_multiple(k, &mut coordinates, &one(k), &wrapped)?;
            powers.push(coordinates);
        }
        let mut products = Vec::with_capacity(dimension);
        for i in 0..dimension {
            let mut row = Vec::with_capacity(dimension);
            for j in 0..dimension {
                let coefficient = &self.products[i % below][j % below];
                row.push(self.multiply_each(k, coefficient, &powers[i / below + j / below])?);
            }
            products.push(row);
        }
        let mut extended = Algebra {
            products,
            derivatives: Vec::new(),
        };
        let of_root = extended.derivative_of_root(k, self, next)?;
        let mut derivatives = Vec::with_capacity(dimension);
        for index in 0..dimension {
            // D(e yʲ) = (D e) yʲ + j e y^(j−1) D y.
            let (e, j) = (index % below, index / below);
            let mut derivative = extended.zero(k);
            for (slot, c) in derivative[below * j..].iter_mut().zip(&self.derivatives[e]) {
                *slot = c.clone();
            }
            if j > 0 {
                let lowered = extended.monomial(k, e + below * (j - 1));
                let product = extended.multiply(k, &lowered, &of_root)?;
                add_multiple(k, &mut derivative, &whole(k, j)?, &product)?;
            }
            derivatives.push(derivative);
        }
        extended.derivatives = derivatives;
        Ok(extended)
    }

    /// The derivative of `y`, from that of its equation `y^d = Σ rⱼ yʲ`:
    /// `(d y^(d−1) − Σ j rⱼ y^(j−1)) D y = Σ (D rⱼ) yʲ`.
    fn derivative_of_root<K: Field<Element = E>>(
        &self,
        k: &K,
        before: &Algebra<E>,
        next: &Extension<E>,
    ) -> Result<MonomialCoordinates<E>> {
        let below = before.dimension();
        let mut factor = self.zero(k);
        factor[below * (next.degree - 1)] = whole(k, next.degree)?;
        let mut right = Vec::with_capacity(self.dimension());
        for (j, r) in next.power.chunks(below).enumerate() {
            right.extend(before.derivative(k, r)?);
            if j > 0 {
                let minus = whole(k, j)?.negate(k)?;
                add_multiple(k, &mut factor[below * (j - 1)..], &minus, r)?;
            }
        }
        let rows = self.multiplication_rows(k, &factor)?;
        solve(k, &rows, &right)?.ok_or(Error::InvalidInput(
            "an algebraic equation has a repeated root",
        ))
    }

    /// `c · v` for `c` in this algebra and `v` in an extension of it, whose
    /// coordinates come in blocks of this algebra's dimension.
    fn multiply_each<K: Field<Element = E>>(
        &self,
        k: &K,
        c: &[Fraction<E>],
        v: &[Fraction<E>],
    ) -> Result<MonomialCoordinates<E>> {
        let mut result = Vec::with_capacity(v.len());
        for block in v.chunks(self.dimension()) {
            result.extend(self.multiply(k, c, block)?);
        }
        Ok(result)
    }
}

fn one<K: Field>(k: &K) -> Fraction<K::Element> {
    Fraction::from_polynomial(k, Polynomial::one(k))
}

fn whole<K: Field>(k: &K, value: usize) -> Result<Fraction<K::Element>> {
    let value = i64::try_from(value).map_err(|_| Error::Internal("an exponent overflowed"))?;
    Ok(Fraction::from_polynomial(
        k,
        Polynomial::constant(k, k.integer(value)?),
    ))
}

/// Adds `factor · values` to the first entries of `sum`.
fn add_multiple<K: Field>(
    k: &K,
    sum: &mut [Fraction<K::Element>],
    factor: &Fraction<K::Element>,
    values: &[Fraction<K::Element>],
) -> Result<()> {
    if factor.is_zero() {
        return Ok(());
    }
    for (slot, value) in sum.iter_mut().zip(values) {
        if !value.is_zero() {
            *slot = slot.add(&factor.multiply(value, k)?, k)?;
        }
    }
    Ok(())
}

/// Polynomial numerators over one common monic denominator.
pub(crate) fn over_common_denominator<K: Field>(
    k: &K,
    values: &[Fraction<K::Element>],
) -> Result<(Vec<Polynomial<K::Element>>, Polynomial<K::Element>)> {
    let mut common = Polynomial::one(k);
    for value in values {
        common = polynomial::least_common_multiple(k, &common, value.denominator())?;
    }
    let mut numerators = Vec::with_capacity(values.len());
    for value in values {
        let missing = polynomial::divide_exact(k, &common, value.denominator())?;
        numerators.push(polynomial::multiply(k, value.numerator(), &missing)?);
    }
    Ok((numerators, common))
}

/// The solution of `rows · v = right`; `None` for a singular matrix.
fn solve<K: Field>(
    k: &K,
    rows: &[Vec<Fraction<K::Element>>],
    right: &[Fraction<K::Element>],
) -> Result<Option<Vec<Fraction<K::Element>>>> {
    let mut cleared = Vec::with_capacity(rows.len());
    let mut values = Vec::with_capacity(rows.len());
    for (row, value) in rows.iter().zip(right) {
        let mut row = row.clone();
        row.push(value.clone());
        let (mut numerators, _) = over_common_denominator(k, &row)?;
        values.push(numerators.pop().unwrap_or_else(Polynomial::zero));
        cleared.push(numerators);
    }
    let Some(found) = linear::solve(k, &cleared, &values)? else {
        return Ok(None);
    };
    found
        .solution
        .into_iter()
        .map(|entry| Fraction::new(k, entry, found.determinant.clone()))
        .collect::<Result<_>>()
        .map(Some)
}

//! A function field of one variable `E`, of degree `n` over `K(x)`, given
//! by an integral basis that is normal at infinity.
//!
//! The basis `b₀ = 1, b₁, …` generates the integral closure of `K[x]` in
//! `E` over `K[x]`, and there are integers `δⱼ` such that `Σ cⱼ bⱼ` has at
//! every place above `x = ∞` a pole of order at most `m` times the
//! ramification index exactly when `deg cⱼ + δⱼ ≤ m` for every `j`. Such a
//! basis always exists (Trager 1984, chapter 2; Hess 2002). Everything else
//! the algorithms need follows from the products `bᵢ bⱼ`, so they don't
//! know how the field was built.

use crate::error::{Error, Result};
use crate::field::Field;
use crate::lattice::Coordinates;
use crate::linear;
use crate::polynomial::{self, Polynomial};

/// An element `Σ numerators[j] bⱼ / denominator`, the denominator monic and
/// without a factor common to all numerators, so equal elements are equal
/// data.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Element<E> {
    pub(crate) numerators: Coordinates<E>,
    pub(crate) denominator: Polynomial<E>,
}

impl<E: Clone + PartialEq + std::fmt::Debug> Element<E> {
    pub fn numerators(&self) -> &[Polynomial<E>] {
        &self.numerators
    }

    pub fn denominator(&self) -> &Polynomial<E> {
        &self.denominator
    }

    pub fn is_zero(&self) -> bool {
        self.numerators.iter().all(Polynomial::is_zero)
    }
}

#[derive(Clone)]
pub struct FunctionField<K: Field> {
    constants: K,
    /// `products[i][j]`: the coordinates of `bᵢ bⱼ`.
    products: Vec<Vec<Coordinates<K::Element>>>,
    /// The `δⱼ`.
    infinity_degrees: Vec<i64>,
}

impl<K: Field> FunctionField<K> {
    /// The caller vouches for the two properties of the basis; only the
    /// shape and `b₀ = 1` are checked.
    pub fn new(
        constants: K,
        products: Vec<Vec<Coordinates<K::Element>>>,
        infinity_degrees: Vec<i64>,
    ) -> Result<Self> {
        let size = infinity_degrees.len();
        let square = products.len() == size
            && products
                .iter()
                .all(|row| row.len() == size && row.iter().all(|c| c.len() == size));
        if size == 0 || !square || infinity_degrees[0] != 0 {
            return Err(Error::InvalidInput("a function field's basis is malformed"));
        }
        let field = FunctionField {
            constants,
            products,
            infinity_degrees,
        };
        if (0..size).any(|j| field.products[0][j] != field.basis_coordinates(j)) {
            return Err(Error::InvalidInput(
                "a function field's basis does not start with 1",
            ));
        }
        Ok(field)
    }

    pub fn constants(&self) -> &K {
        &self.constants
    }

    /// `[E : K(x)]`.
    pub fn degree(&self) -> usize {
        self.infinity_degrees.len()
    }

    pub fn infinity_degrees(&self) -> &[i64] {
        &self.infinity_degrees
    }

    /// The degree over `K` of the field of constants of `E`: the dimension
    /// of the functions without poles. It is 1 exactly when `E` stays a
    /// field over the algebraic closure of `K` (characteristic zero or a
    /// perfect `K`).
    pub fn constant_field_degree(&self) -> usize {
        self.infinity_degrees.iter().filter(|&&d| d == 0).count()
    }

    /// For a field of constants of degree 1: `m n + 1 − g` is the dimension
    /// of the functions with poles of order at most `m` at infinity, for
    /// large `m`, and it is `Σ (m − δⱼ + 1)`.
    pub fn genus(&self) -> Result<usize> {
        let total: i64 = self.infinity_degrees.iter().sum();
        usize::try_from(total + 1 - self.degree() as i64)
            .map_err(|_| Error::Internal("the genus is negative"))
    }

    pub fn zero_coordinates(&self) -> Coordinates<K::Element> {
        vec![Polynomial::zero(); self.degree()]
    }

    /// The coordinates of `bⱼ`.
    pub fn basis_coordinates(&self, j: usize) -> Coordinates<K::Element> {
        let mut coordinates = self.zero_coordinates();
        coordinates[j] = Polynomial::one(&self.constants);
        coordinates
    }

    /// The coordinates of a polynomial in `x`.
    pub fn polynomial_coordinates(&self, p: &Polynomial<K::Element>) -> Coordinates<K::Element> {
        let mut coordinates = self.zero_coordinates();
        coordinates[0] = p.clone();
        coordinates
    }

    /// The product of two integral elements.
    pub fn multiply_coordinates(
        &self,
        a: &[Polynomial<K::Element>],
        b: &[Polynomial<K::Element>],
    ) -> Result<Coordinates<K::Element>> {
        let k = &self.constants;
        let mut result = self.zero_coordinates();
        for (i, x) in a.iter().enumerate() {
            for (j, y) in b.iter().enumerate() {
                if x.is_zero() || y.is_zero() {
                    continue;
                }
                let product = polynomial::multiply(k, x, y)?;
                for (slot, entry) in result.iter_mut().zip(&self.products[i][j]) {
                    if !entry.is_zero() {
                        let term = polynomial::multiply(k, &product, entry)?;
                        *slot = polynomial::add(k, slot, &term)?;
                    }
                }
            }
        }
        Ok(result)
    }

    /// The matrix of `v ↦ a v` in the basis, by rows.
    pub(crate) fn multiplication_rows(
        &self,
        a: &[Polynomial<K::Element>],
    ) -> Result<Vec<Coordinates<K::Element>>> {
        let size = self.degree();
        let mut rows = vec![Vec::with_capacity(size); size];
        for j in 0..size {
            let image = self.multiply_coordinates(a, &self.basis_coordinates(j))?;
            for (row, entry) in rows.iter_mut().zip(image) {
                row.push(entry);
            }
        }
        Ok(rows)
    }

    /// `Σ numerators[j] bⱼ / denominator` in its unique form.
    pub fn element(
        &self,
        numerators: Coordinates<K::Element>,
        denominator: Polynomial<K::Element>,
    ) -> Result<Element<K::Element>> {
        let k = &self.constants;
        if numerators.len() != self.degree() {
            return Err(Error::InvalidInput("an element has too few coordinates"));
        }
        let (numerators, denominator) = lowest_terms(k, numerators, denominator)?;
        Ok(Element {
            numerators,
            denominator,
        })
    }

    pub fn add(
        &self,
        a: &Element<K::Element>,
        b: &Element<K::Element>,
    ) -> Result<Element<K::Element>> {
        let k = &self.constants;
        let mut numerators = Vec::with_capacity(self.degree());
        for (x, y) in a.numerators.iter().zip(&b.numerators) {
            numerators.push(polynomial::add(
                k,
                &polynomial::multiply(k, x, &b.denominator)?,
                &polynomial::multiply(k, y, &a.denominator)?,
            )?);
        }
        self.element(
            numerators,
            polynomial::multiply(k, &a.denominator, &b.denominator)?,
        )
    }

    /// `factor · a` for a constant.
    pub fn scale(
        &self,
        a: &Element<K::Element>,
        factor: &K::Element,
    ) -> Result<Element<K::Element>> {
        let k = &self.constants;
        let mut numerators = Vec::with_capacity(self.degree());
        for entry in &a.numerators {
            numerators.push(polynomial::scale(k, entry, factor)?);
        }
        self.element(numerators, a.denominator.clone())
    }

    pub fn subtract(
        &self,
        a: &Element<K::Element>,
        b: &Element<K::Element>,
    ) -> Result<Element<K::Element>> {
        let minus_one = self.constants.negate(&self.constants.one())?;
        self.add(a, &self.scale(b, &minus_one)?)
    }

    pub fn multiply(
        &self,
        a: &Element<K::Element>,
        b: &Element<K::Element>,
    ) -> Result<Element<K::Element>> {
        self.element(
            self.multiply_coordinates(&a.numerators, &b.numerators)?,
            polynomial::multiply(&self.constants, &a.denominator, &b.denominator)?,
        )
    }

    /// [`Error::NotInvertible`] for zero.
    pub fn inverse(&self, a: &Element<K::Element>) -> Result<Element<K::Element>> {
        let k = &self.constants;
        let rows = self.multiplication_rows(&a.numerators)?;
        let Some(found) = linear::solve(k, &rows, &self.basis_coordinates(0))? else {
            return Err(Error::NotInvertible);
        };
        let mut numerators = Vec::with_capacity(self.degree());
        for entry in &found.solution {
            numerators.push(polynomial::multiply(k, entry, &a.denominator)?);
        }
        self.element(numerators, found.determinant)
    }

    /// The least `m` such that `a` is in `x^m` times the integral closure
    /// at infinity; `None` for zero.
    pub fn degree_at_infinity(&self, a: &Element<K::Element>) -> Option<i64> {
        let below = a.denominator.degree_or_zero() as i64;
        a.numerators
            .iter()
            .zip(&self.infinity_degrees)
            .filter_map(|(entry, degree)| Some(entry.degree()? as i64 - below + degree))
            .max()
    }

    /// The matrix of the traces of the `bᵢ bⱼ`.
    pub(crate) fn trace_matrix(&self) -> Result<Vec<Coordinates<K::Element>>> {
        let k = &self.constants;
        let size = self.degree();
        let mut traces = Vec::with_capacity(size);
        for product in &self.products {
            let mut trace = Polynomial::zero();
            for (j, image) in product.iter().enumerate() {
                trace = polynomial::add(k, &trace, &image[j])?;
            }
            traces.push(trace);
        }
        let mut rows = Vec::with_capacity(size);
        for products in &self.products {
            let mut row = Vec::with_capacity(size);
            for product in products {
                let mut trace = Polynomial::zero();
                for (entry, of_basis) in product.iter().zip(&traces) {
                    let term = polynomial::multiply(k, entry, of_basis)?;
                    trace = polynomial::add(k, &trace, &term)?;
                }
                row.push(trace);
            }
            rows.push(row);
        }
        Ok(rows)
    }

    /// The discriminant `det Tr(bᵢ bⱼ)` up to sign, whose roots are the
    /// finite branch points.
    pub fn discriminant(&self) -> Result<Polynomial<K::Element>> {
        linear::determinant(&self.constants, &self.trace_matrix()?)
    }

    /// The same basis over another field of constants; `None` when `image`
    /// is undefined for a coefficient. Whether the result is a function
    /// field with a normal integral basis is for the caller to know: it is
    /// for an extension of the constants, and for a reduction only under
    /// the conditions of [`crate::torsion`].
    pub(crate) fn with_constants<L: Field>(
        &self,
        constants: &L,
        image: &impl Fn(&K::Element) -> Result<Option<L::Element>>,
    ) -> Result<Option<FunctionField<L>>> {
        let mut products = Vec::with_capacity(self.degree());
        for row in &self.products {
            let mut mapped = Vec::with_capacity(self.degree());
            for coordinates in row {
                match map_coordinates(constants, coordinates, image)? {
                    Some(coordinates) => mapped.push(coordinates),
                    None => return Ok(None),
                }
            }
            products.push(mapped);
        }
        Ok(Some(FunctionField {
            constants: constants.clone(),
            products,
            infinity_degrees: self.infinity_degrees.clone(),
        }))
    }
}

/// Each coefficient of `p` mapped; `None` when one has no image.
pub(crate) fn map_polynomial<E, L: Field>(
    l: &L,
    p: &Polynomial<E>,
    image: &impl Fn(&E) -> Result<Option<L::Element>>,
) -> Result<Option<Polynomial<L::Element>>>
where
    E: Clone + PartialEq + std::fmt::Debug,
{
    let mut coefficients = Vec::with_capacity(p.coefficients().len());
    for c in p.coefficients() {
        match image(c)? {
            Some(c) => coefficients.push(c),
            None => return Ok(None),
        }
    }
    Ok(Some(Polynomial::new(l, coefficients)))
}

pub(crate) fn map_coordinates<E, L: Field>(
    l: &L,
    coordinates: &[Polynomial<E>],
    image: &impl Fn(&E) -> Result<Option<L::Element>>,
) -> Result<Option<Coordinates<L::Element>>>
where
    E: Clone + PartialEq + std::fmt::Debug,
{
    let mut mapped = Vec::with_capacity(coordinates.len());
    for p in coordinates {
        match map_polynomial(l, p, image)? {
            Some(p) => mapped.push(p),
            None => return Ok(None),
        }
    }
    Ok(Some(mapped))
}

/// Numerators and their common denominator, which becomes monic, without
/// a factor common to all of them.
pub(crate) fn lowest_terms<K: Field>(
    k: &K,
    numerators: Coordinates<K::Element>,
    denominator: Polynomial<K::Element>,
) -> Result<(Coordinates<K::Element>, Polynomial<K::Element>)> {
    if denominator.is_zero() {
        return Err(Error::NotInvertible);
    }
    let mut common = denominator.clone();
    for entry in &numerators {
        if common.is_constant() {
            break;
        }
        common = polynomial::gcd(k, &common, entry)?;
    }
    let lead = k.inverse(&denominator.leading_coefficient(k))?;
    // Dividing by the monic common factor and by the leading coefficient.
    let common = polynomial::monic(k, &common)?;
    let reduce = |p: &Polynomial<K::Element>| {
        let p = if common.is_constant() {
            p.clone()
        } else {
            polynomial::divide_exact(k, p, &common)?
        };
        polynomial::scale(k, &p, &lead)
    };
    let mut reduced = Vec::with_capacity(numerators.len());
    for entry in &numerators {
        reduced.push(reduce(entry)?);
    }
    Ok((reduced, reduce(&denominator)?))
}

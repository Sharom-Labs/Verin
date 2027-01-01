//! Derivations of a function field.
//!
//! A derivation `D` of `E` is fixed by what it does to `K[x]` and to the
//! integral basis. [`Derivation`] is the first part. For algebraic
//! functions it is `d/dx` ([`OrdinaryDerivation`]); for a root over a tower
//! of logarithms and exponentials, `x` stands for the top generator `t`,
//! and it is the tower's derivation, which also acts on the coefficients.
//! [`hermite`](crate::hermite) needs nothing else, so it serves both.

use crate::error::{Error, Result};
use crate::field::Field;
use crate::function_field::{Element, FunctionField, map_coordinates, map_polynomial};
use crate::lattice::Coordinates;
use crate::polynomial::{self, Polynomial};

/// A derivation of `K[x]` into itself.
pub trait Derivation<K: Field> {
    fn apply(&self, k: &K, p: &Polynomial<K::Element>) -> Result<Polynomial<K::Element>>;
}

/// `d/dx`, with the coefficients constant.
#[derive(Clone, Copy, Debug)]
pub struct OrdinaryDerivation;

impl<K: Field> Derivation<K> for OrdinaryDerivation {
    fn apply(&self, k: &K, p: &Polynomial<K::Element>) -> Result<Polynomial<K::Element>> {
        polynomial::derivative(k, p)
    }
}

/// The derivatives of the integral basis:
/// `denominator · D bⱼ = Σ numerators[j][i] bᵢ`.
#[derive(Clone, Debug)]
pub struct BasisDerivatives<E> {
    pub(crate) numerators: Vec<Coordinates<E>>,
    /// Monic and square-free.
    pub(crate) denominator: Polynomial<E>,
}

impl<E: Clone + PartialEq + std::fmt::Debug> BasisDerivatives<E> {
    /// The denominator of the derivatives of an integral basis divides the
    /// product of the branch points, so it is square-free: a local
    /// parameter `t` at a place of index `e` above `x = a` has
    /// `dt/dx ~ t^(1−e)`, and multiplying by `x − a ~ t^e` leaves an
    /// integral element. This is for the caller to arrange.
    pub fn new(numerators: Vec<Coordinates<E>>, denominator: Polynomial<E>) -> Self {
        BasisDerivatives {
            numerators,
            denominator,
        }
    }

    pub(crate) fn with_constants<L: Field>(
        &self,
        constants: &L,
        image: &impl Fn(&E) -> Result<Option<L::Element>>,
    ) -> Result<Option<BasisDerivatives<L::Element>>> {
        let mut numerators = Vec::with_capacity(self.numerators.len());
        for coordinates in &self.numerators {
            match map_coordinates(constants, coordinates, image)? {
                Some(coordinates) => numerators.push(coordinates),
                None => return Ok(None),
            }
        }
        Ok(
            map_polynomial(constants, &self.denominator, image)?.map(|denominator| {
                BasisDerivatives {
                    numerators,
                    denominator,
                }
            }),
        )
    }
}

impl<K: Field> FunctionField<K> {
    /// `D a`.
    pub fn derivative(
        &self,
        derivatives: &BasisDerivatives<K::Element>,
        derivation: &impl Derivation<K>,
        a: &Element<K::Element>,
    ) -> Result<Element<K::Element>> {
        let k = self.constants();
        // D(Σ uⱼ bⱼ) = Σ (D uⱼ) bⱼ + Σ uⱼ D bⱼ over `derivatives.denominator`.
        let mut numerators = self.zero_coordinates();
        for (j, entry) in a.numerators.iter().enumerate() {
            let own =
                polynomial::multiply(k, &derivation.apply(k, entry)?, &derivatives.denominator)?;
            numerators[j] = polynomial::add(k, &numerators[j], &own)?;
            for (slot, of_basis) in numerators.iter_mut().zip(&derivatives.numerators[j]) {
                let term = polynomial::multiply(k, entry, of_basis)?;
                *slot = polynomial::add(k, slot, &term)?;
            }
        }
        // D(u/d) = (D u · d − u · D d)/d².
        let of_denominator = polynomial::multiply(
            k,
            &derivation.apply(k, &a.denominator)?,
            &derivatives.denominator,
        )?;
        let mut quotient = Vec::with_capacity(self.degree());
        for (top, entry) in numerators.iter().zip(&a.numerators) {
            quotient.push(polynomial::subtract(
                k,
                &polynomial::multiply(k, top, &a.denominator)?,
                &polynomial::multiply(k, entry, &of_denominator)?,
            )?);
        }
        let square = polynomial::multiply(k, &a.denominator, &a.denominator)?;
        self.element(
            quotient,
            polynomial::multiply(k, &square, &derivatives.denominator)?,
        )
    }

    /// `D u / u`; [`Error::NotInvertible`] for zero.
    pub fn logarithmic_derivative(
        &self,
        derivatives: &BasisDerivatives<K::Element>,
        derivation: &impl Derivation<K>,
        u: &Element<K::Element>,
    ) -> Result<Element<K::Element>> {
        if u.is_zero() {
            return Err(Error::NotInvertible);
        }
        let derivative = self.derivative(derivatives, derivation, u)?;
        self.multiply(&derivative, &self.inverse(u)?)
    }
}

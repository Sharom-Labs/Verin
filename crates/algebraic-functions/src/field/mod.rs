//! Fields of constants: the rationals, number fields `ℚ[s]/(q)`, and the
//! integers modulo a prime. Everything above is generic over [`Field`], so
//! the same code computes on a curve and on its reductions.

mod number_field;
mod prime;
mod rational;

use verin_execution::Run;

use crate::error::Result;
use crate::polynomial::Polynomial;

pub use number_field::NumberField;
pub use prime::PrimeField;
pub use rational::RationalField;

/// A field and the operations on its elements. The field is a value holding
/// what its elements share (the run, a modulus); elements are plain data in
/// a unique form, so derived equality is equality.
pub trait Field: Clone {
    type Element: Clone + PartialEq + std::fmt::Debug;

    fn run(&self) -> &Run;
    fn zero(&self) -> Self::Element;
    fn one(&self) -> Self::Element;
    /// The image of an integer.
    fn integer(&self, value: i64) -> Result<Self::Element>;
    fn is_zero(&self, a: &Self::Element) -> bool;
    fn add(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element>;
    fn subtract(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element>;
    fn multiply(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element>;
    fn negate(&self, a: &Self::Element) -> Result<Self::Element>;
    /// [`Error::NotInvertible`](crate::Error::NotInvertible) for zero.
    fn inverse(&self, a: &Self::Element) -> Result<Self::Element>;

    fn is_one(&self, a: &Self::Element) -> bool {
        *a == self.one()
    }

    fn divide(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element> {
        self.multiply(a, &self.inverse(b)?)
    }

    /// The monic greatest common divisor by a faster route than Euclid's
    /// algorithm, or `None` to use that.
    fn faster_gcd(
        &self,
        _a: &Polynomial<Self::Element>,
        _b: &Polynomial<Self::Element>,
    ) -> Result<Option<Polynomial<Self::Element>>> {
        Ok(None)
    }
}

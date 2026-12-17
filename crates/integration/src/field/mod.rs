//! Coefficient fields of the rational-function algorithms: the rationals,
//! rational functions of the parameters (symbols and other parts free of
//! the integration variable), and simple algebraic extensions `K[t]/(q)`
//! of either.
//!
//! A field is a value (`RationalField`, `ParameterField`,
//! `ExtensionField`) holding what its elements share: the call's context,
//! the modulus of an extension, the conditions collected on the
//! parameters. Elements are plain data.

mod extension;
mod parameters;
mod rational;

use cedar_kernel::{Ctx, Error, ErrorKind};

pub(crate) use extension::ExtensionField;
pub(crate) use parameters::{ParameterField, ParameterFraction};
pub(crate) use rational::RationalField;

/// A field and the operations on its elements.
pub(crate) trait Field {
    type Element: Clone + PartialEq + std::fmt::Debug;

    fn ctx(&self) -> &Ctx<'_>;
    fn zero(&self) -> Self::Element;
    fn one(&self) -> Self::Element;
    fn integer(&self, value: i64) -> Result<Self::Element, Error>;
    fn is_zero(&self, a: &Self::Element) -> bool;
    fn add(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element, Error>;
    fn subtract(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element, Error>;
    fn multiply(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element, Error>;
    fn negate(&self, a: &Self::Element) -> Result<Self::Element, Error>;
    /// The inverse of a nonzero element. Over the parameters, the
    /// element's numerator is recorded as a condition (it must not vanish
    /// where the generic answer is used); in an extension by a reducible
    /// modulus, a zero divisor gives [`not_a_field`].
    fn inverse(&self, a: &Self::Element) -> Result<Self::Element, Error>;

    fn is_one(&self, a: &Self::Element) -> bool {
        *a == self.one()
    }

    fn divide(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element, Error> {
        self.multiply(a, &self.inverse(b)?)
    }

    fn check(&self) -> Result<(), Error> {
        Ok(self.ctx().check()?)
    }
}

/// An extension modulus that is not irreducible: some element has no
/// inverse. Callers fall back to another form.
pub(crate) fn not_a_field() -> Error {
    Error::new(
        ErrorKind::Internal,
        "an algebraic extension's modulus is reducible: an element has no inverse",
    )
}

/// Whether `error` is [`not_a_field`].
pub(crate) fn is_not_a_field(error: &Error) -> bool {
    matches!(error.kind, ErrorKind::Internal) && error.message.contains("modulus is reducible")
}

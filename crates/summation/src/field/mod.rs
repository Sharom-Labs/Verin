//! The same modules as in `verin-differential-equations`, but for
//! [`ConstantField::is_generic`]; see "Shared algebra" in
//! docs/design/recurrences-and-summation.md.
//!
//! The fields the algorithms compute in: the constants (rational functions
//! of the parameters, [`ParameterField`]), simple algebraic extensions of
//! them ([`ExtensionField`]), and the rational functions of the
//! independent variable over either ([`FunctionField`]).
//!
//! A field is a value holding what its elements share; elements are plain
//! data, and equal elements are equal data.

mod extension;
mod function;
mod integers;
mod parameters;
mod roots;
mod scales;
mod work;

use verin_kernel::{Ctx, Error, ErrorKind, Rational};

use crate::polynomial::{self, Polynomial};

pub use extension::ExtensionField;
pub use function::{Fraction, FunctionField};
pub use parameters::{ParameterField, ParameterFraction};
pub use roots::{integer_roots, roots};
pub use work::{WORK, is_work_limit};

/// A field and the operations on its elements.
pub trait Field {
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

    /// The monic greatest common divisor of two polynomials, where the field
    /// has a better way than Euclid's algorithm.
    fn common_divisor(
        &self,
        _a: &Polynomial<Self::Element>,
        _b: &Polynomial<Self::Element>,
    ) -> Result<Option<Polynomial<Self::Element>>, Error> {
        Ok(None)
    }

    fn is_one(&self, a: &Self::Element) -> bool {
        *a == self.one()
    }

    fn divide(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element, Error> {
        self.multiply(a, &self.inverse(b)?)
    }

    /// `numerator / denominator` for a nonzero `denominator`.
    fn ratio(&self, numerator: i64, denominator: i64) -> Result<Self::Element, Error> {
        self.divide(&self.integer(numerator)?, &self.integer(denominator)?)
    }

    fn check(&self) -> Result<(), Error> {
        Ok(self.ctx().check()?)
    }
}

/// A field of constants: polynomials over it can be factored, and its
/// rational numbers recognized.
pub trait ConstantField: Field {
    /// The monic irreducible factors of positive degree of a nonzero `p`,
    /// with their multiplicities.
    #[allow(clippy::type_complexity)]
    fn factor(
        &self,
        p: &Polynomial<Self::Element>,
    ) -> Result<Vec<(Polynomial<Self::Element>, usize)>, Error>;

    /// Whether elements stand for more than one number, as with parameters:
    /// that something does not exist is then not said for special values.
    fn is_generic(&self) -> bool;

    /// The value of an element that is a rational number.
    fn rational_value(&self, a: &Self::Element) -> Option<Rational>;

    /// The value of an element that is a (small) integer.
    fn integer_value(&self, a: &Self::Element) -> Option<i64> {
        let value = self.rational_value(a)?;
        value.is_integer().then(|| value.numerator().to_i64())?
    }

    /// The exponents of these elements, none of them zero, over some that
    /// are multiplicatively independent: one row for each of those. `None`
    /// where the field cannot say. Elements are positive in the sense of
    /// [`ConstantField::is_negative`].
    fn exponents(&self, _values: &[Self::Element]) -> Result<Option<Vec<Vec<i64>>>, Error> {
        Ok(None)
    }

    /// Whether `-a` is the one of `a` and `-a` that products are written
    /// with.
    fn is_negative(&self, a: &Self::Element) -> bool {
        self.rational_value(a)
            .is_some_and(|value| value.signum() < 0)
    }

    /// A square root in the field, if there is one.
    fn square_root(&self, a: &Self::Element) -> Result<Option<Self::Element>, Error>
    where
        Self: Sized,
    {
        if self.is_zero(a) {
            return Ok(Some(a.clone()));
        }
        let square = Polynomial::new(self, vec![self.negate(a)?, self.zero(), self.one()]);
        for (factor, _) in self.factor(&square)? {
            if factor.degree() == Some(1) {
                return Ok(Some(self.negate(&factor.coefficient(self, 0))?));
            }
        }
        Ok(None)
    }
}

/// Splits `p` into its monic square-free parts, one for each multiplicity,
/// and factors each part with `each`.
#[allow(clippy::type_complexity)]
pub(crate) fn factor_square_free_parts<K: Field>(
    k: &K,
    p: &Polynomial<K::Element>,
    mut each: impl FnMut(&Polynomial<K::Element>) -> Result<Vec<Polynomial<K::Element>>, Error>,
) -> Result<Vec<(Polynomial<K::Element>, usize)>, Error> {
    let mut factors = Vec::new();
    for (index, part) in polynomial::square_free(k, p)?.iter().enumerate() {
        match part.degree_or_zero() {
            0 => {}
            1 => factors.push((part.clone(), index + 1)),
            _ => factors.extend(each(part)?.into_iter().map(|factor| (factor, index + 1))),
        }
    }
    Ok(factors)
}

/// An extension modulus that is not irreducible: some element has no
/// inverse.
pub fn not_a_field() -> Error {
    Error::new(
        ErrorKind::Internal,
        "an algebraic extension's modulus is reducible: an element has no inverse",
    )
}

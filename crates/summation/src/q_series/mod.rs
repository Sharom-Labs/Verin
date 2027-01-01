//! Sums of q-hypergeometric terms: the quotient of consecutive terms is a
//! rational function of `x = qᵏ`, and a step of `k` is `x ↦ q x`.
//!
//! `q` is one of the parameters of the field of constants, so it is an
//! indeterminate and no root of unity. An answer, as an identity at `x = qᵏ`,
//! holds for a number `q` only where no denominator in the term and in the
//! answer vanishes for any `k` of the range: a root of unity, 0, and 1 can
//! fail for some `k` and not for others. That nothing exists says nothing
//! about any number `q`.
//!
//! - [`telescoping`]: q-Gosper, for several summands at once;
//! - [`creative`]: q-Zeilberger, recurrences for a sum in `n` by `qⁿ`.
//!
//! G. Gasper, M. Rahman, Basic Hypergeometric Series, 2nd edition, 2004.

pub mod creative;
pub mod telescoping;

use verin_kernel::{Error, Integer};
use verin_polynomials::MultivariateIntegerPolynomial;

use crate::field::{Field, Fraction, FunctionField, ParameterField};
use crate::polynomial::{self, Polynomial};
use crate::reading::Constant;

/// The functions of `x = qᵏ`, with `q` the parameter of this index.
pub struct Base<'f, 'b, 'c, 'w> {
    pub functions: &'f FunctionField<'b, ParameterField<'c, 'w>>,
    pub index: usize,
}

impl<'f, 'b, 'c, 'w> Base<'f, 'b, 'c, 'w> {
    pub fn new(
        functions: &'f FunctionField<'b, ParameterField<'c, 'w>>,
        index: usize,
    ) -> Result<Self, Error> {
        if index >= functions.constants.count {
            return Err(crate::internal("q is not one of the parameters"));
        }
        Ok(Base { functions, index })
    }

    /// `qᵉ`.
    pub fn power(&self, exponent: i64) -> Result<Constant, Error> {
        let k = self.functions.constants;
        let size = u32::try_from(exponent.unsigned_abs())
            .map_err(|_| crate::internal("an exponent of q is too large"))?;
        let q = Polynomial::constant(k, k.parameter(self.index)?);
        let raised = polynomial::power(k, &q, size)?.coefficient(k, 0);
        if exponent < 0 {
            k.inverse(&raised)
        } else {
            Ok(raised)
        }
    }

    /// The `e` with `a = qᵉ`, if there is one.
    pub fn exponent(&self, a: &Constant) -> Option<i64> {
        let side = |p: &MultivariateIntegerPolynomial| {
            let [(monomial, value)] = p.terms() else {
                return None;
            };
            let own = monomial.exponents().get(self.index).copied()?;
            (*value == Integer::ONE && monomial.total_degree() == u64::from(own))
                .then_some(i64::from(own))
        };
        Some(side(&a.numerator)? - side(&a.denominator)?)
    }

    /// `p(qʰ x)`.
    pub fn dilate(&self, p: &Polynomial<Constant>, by: i64) -> Result<Polynomial<Constant>, Error> {
        let k = self.functions.constants;
        let step = self.power(by)?;
        let mut scale = k.one();
        let mut found = Vec::with_capacity(p.coefficients().len());
        for c in p.coefficients() {
            found.push(k.multiply(c, &scale)?);
            scale = k.multiply(&scale, &step)?;
        }
        Ok(Polynomial::new(k, found))
    }

    /// `a(qʰ x)`.
    pub fn dilate_fraction(
        &self,
        a: &Fraction<Constant>,
        by: i64,
    ) -> Result<Fraction<Constant>, Error> {
        self.functions.fraction(
            &self.dilate(&a.numerator, by)?,
            &self.dilate(&a.denominator, by)?,
        )
    }

    /// The `h` for which `p(x)` is `s(qʰ x)` up to a constant, for monic
    /// irreducible `p` and `s` other than `x`.
    fn distance(
        &self,
        p: &Polynomial<Constant>,
        s: &Polynomial<Constant>,
    ) -> Result<Option<i64>, Error> {
        let k = self.functions.constants;
        let degree = p.degree_or_zero();
        let (low, other) = (p.coefficient(k, 0), s.coefficient(k, 0));
        if degree == 0 || degree != s.degree_or_zero() || k.is_zero(&low) || k.is_zero(&other) {
            return Ok(None);
        }
        // The constant coefficients have the quotient q^(h degree).
        let Some(total) = self.exponent(&k.divide(&other, &low)?) else {
            return Ok(None);
        };
        if total % degree as i64 != 0 {
            return Ok(None);
        }
        let h = total / degree as i64;
        Ok((polynomial::monic(k, &self.dilate(s, h)?)? == *p).then_some(h))
    }

    /// The quotient `1 - a qᵏ` of consecutive values of the q-Pochhammer
    /// symbol `(a; q)ₖ`.
    pub fn pochhammer_ratio(&self, a: &Constant) -> Result<Fraction<Constant>, Error> {
        let k = self.functions.constants;
        Ok(self
            .functions
            .polynomial(&Polynomial::new(k, vec![k.one(), k.negate(a)?])))
    }

    /// The products `Π_{j<k} r(qʲ)` for `k = 0, …, count - 1`: the values of
    /// a term with this quotient, divided by the first; `None` where a
    /// factor has a pole.
    pub fn products(
        &self,
        ratio: &Fraction<Constant>,
        count: usize,
    ) -> Result<Option<Vec<Constant>>, Error> {
        let k = self.functions.constants;
        let mut value = k.one();
        let mut found = Vec::with_capacity(count);
        for index in 0..count {
            k.check()?;
            found.push(value.clone());
            if index + 1 == count {
                break;
            }
            let Some(factor) = self.value_at(ratio, index as i64)? else {
                return Ok(None);
            };
            value = k.multiply(&value, &factor)?;
        }
        Ok(Some(found))
    }

    /// `a(qᵏ)`, or `None` at a pole.
    pub fn value_at(&self, a: &Fraction<Constant>, at: i64) -> Result<Option<Constant>, Error> {
        let k = self.functions.constants;
        let x = self.power(at)?;
        let below = polynomial::evaluate(k, &a.denominator, &x)?;
        if k.is_zero(&below) {
            return Ok(None);
        }
        let above = polynomial::evaluate(k, &a.numerator, &x)?;
        Ok(Some(k.divide(&above, &below)?))
    }
}

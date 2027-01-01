//! The work of the algorithms, counted: how much one problem may take.
//!
//! Every step of every method is arithmetic in a [`ParameterField`], so
//! counting there covers all of them, and an answer does not depend on the
//! speed of the machine. The cost of an operation is estimated before it is
//! begun, from the sizes of its operands. A product has at most as many
//! words as it costs, so what is left bounds the memory as well.

use verin_kernel::{Error, ErrorKind};
use verin_polynomials::MultivariateIntegerPolynomial as Polynomial;

use super::parameters::ParameterField;
use crate::polynomial_error;

/// The work for one problem, about one unit for a product of two words.
pub const WORK: u64 = 1 << 23;

/// The most words of a product.
const SIZE: u64 = 1 << 16;

/// The words of the coefficients of `p`, at least one for each term.
fn size(p: &Polynomial) -> u64 {
    p.terms()
        .iter()
        .map(|(_, value)| 1 + value.bit_length() / 64)
        .sum()
}

impl ParameterField<'_, '_> {
    /// Takes `cost` from what is left. The error says that nothing was
    /// found, which is not that nothing exists.
    pub fn spend(&self, cost: u64) -> Result<(), Error> {
        match self.work.get().checked_sub(cost) {
            Some(rest) => {
                self.work.set(rest);
                Ok(())
            }
            None => {
                self.work.set(0);
                Err(work_limit())
            }
        }
    }

    /// The work that is left.
    pub fn work_left(&self) -> u64 {
        self.work.get()
    }

    /// Sets the work that is left.
    pub fn allow(&self, work: u64) {
        self.work.set(work);
    }

    /// `p q`.
    pub(crate) fn product(&self, p: &Polynomial, q: &Polynomial) -> Result<Polynomial, Error> {
        let cost = size(p).saturating_mul(size(q)).saturating_add(1);
        if cost > SIZE {
            let most = (p.terms().len() as u64).saturating_mul(q.terms().len() as u64);
            if most > SIZE {
                return Err(work_limit());
            }
        }
        self.spend(cost)?;
        p.multiply(q, self.ctx.run()).map_err(polynomial_error)
    }

    /// The work of a greatest common divisor.
    pub(crate) fn spend_common(&self, p: &Polynomial, q: &Polynomial) -> Result<(), Error> {
        if p.terms().len() == 1 || q.terms().len() == 1 {
            return self.spend(size(p) + size(q));
        }
        self.spend(common_cost(p, q))
    }

    pub(crate) fn spend_factoring(&self, p: &Polynomial) -> Result<(), Error> {
        self.spend(common_cost(p, p).saturating_mul(4))
    }
}

/// About the work of evaluating both at numbers larger than the
/// coefficients: the boxes of exponents, times the words of a coefficient.
fn common_cost(p: &Polynomial, q: &Polynomial) -> u64 {
    let variables = p.variable_count();
    let mut cells = 1u64;
    for variable in 0..variables {
        let degree = [p, q]
            .iter()
            .flat_map(|p| p.terms())
            .filter_map(|(monomial, _)| monomial.exponents().get(variable))
            .max()
            .copied()
            .unwrap_or(0);
        cells = cells.saturating_mul(u64::from(degree) + 1);
    }
    let words = |p: &Polynomial| {
        p.terms()
            .iter()
            .map(|(_, value)| 1 + value.bit_length() / 64)
            .max()
            .unwrap_or(1)
    };
    let sizes = size(p).saturating_add(size(q));
    sizes
        .saturating_mul(4)
        .saturating_add(cells.saturating_mul(words(p).max(words(q)).saturating_add(1)))
}

fn work_limit() -> Error {
    Error::new(
        ErrorKind::SolutionNotFound,
        "the work limit of the summation methods was reached; an answer may exist",
    )
}

/// Whether a method stopped because its work was used up.
pub fn is_work_limit(error: &Error) -> bool {
    error.kind == ErrorKind::SolutionNotFound
}

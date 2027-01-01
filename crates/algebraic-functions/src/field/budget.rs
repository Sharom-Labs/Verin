//! How much work a computation may do.

use std::cell::Cell;

use verin_arithmetic::Rational;
use verin_execution::Run;
use verin_polynomials::MultivariateIntegerPolynomial;

use crate::error::{Error, Result};

/// Work that is left, counted in products of machine words instead of timed,
/// so that an answer does not depend on the machine.
///
/// An operation creates about as many words as it costs, or fewer. So this
/// bounds memory too.
#[derive(Debug)]
pub struct Allowance(Cell<u64>);

impl Allowance {
    pub fn new(work: u64) -> Self {
        Allowance(Cell::new(work))
    }

    pub fn left(&self) -> u64 {
        self.0.get()
    }
}

/// The run of a field and its allowance, if it has one. Fields made from
/// another one share both.
#[derive(Clone, Copy)]
pub struct Budget<'r> {
    pub run: &'r Run,
    pub allowance: Option<&'r Allowance>,
}

impl<'r> Budget<'r> {
    pub fn unlimited(run: &'r Run) -> Self {
        Budget {
            run,
            allowance: None,
        }
    }

    /// Takes the work off the allowance, or ends with
    /// [`Error::WorkLimit`]. `work` is computed only if there is one.
    #[inline]
    pub(super) fn spend(&self, work: impl FnOnce() -> u64) -> Result<()> {
        let Some(Allowance(left)) = self.allowance else {
            return Ok(());
        };
        let rest = left.get().checked_sub(work());
        left.set(rest.unwrap_or(0));
        rest.map(|_| ()).ok_or(Error::WorkLimit)
    }
}

fn words(bits: u64) -> u64 {
    1 + bits / 64
}

/// The length of a rational number.
pub(super) fn length(a: &Rational) -> u64 {
    words(a.numerator().bit_length()) + words(a.denominator().bit_length())
}

/// The number of terms and the length of the longest coefficient.
fn size(p: &MultivariateIntegerPolynomial) -> [u64; 2] {
    let bits = p.terms().iter().map(|(_, c)| c.bit_length()).max();
    [p.terms().len() as u64, words(bits.unwrap_or(0))]
}

pub(super) fn of_product(
    a: &MultivariateIntegerPolynomial,
    b: &MultivariateIntegerPolynomial,
) -> u64 {
    let ([m, a], [n, b]) = (size(a), size(b));
    m.saturating_mul(n).saturating_mul(a.saturating_mul(b))
}

/// A gcd is computed with the integers that the polynomials become at a
/// large point, so it costs as much as their product in dense form.
pub(super) fn of_gcd(a: &MultivariateIntegerPolynomial, b: &MultivariateIntegerPolynomial) -> u64 {
    let dense = |p: &MultivariateIntegerPolynomial| {
        let degrees = (0..p.variable_count()).map(|variable| {
            let exponents = p.terms().iter().map(|(m, _)| m.exponents()[variable]);
            u64::from(exponents.max().unwrap_or(0)) + 1
        });
        degrees
            .fold(1, u64::saturating_mul)
            .saturating_mul(size(p)[1])
    };
    let (a, b) = (dense(a), dense(b));
    a.saturating_mul(b).saturating_add(a).saturating_add(b)
}

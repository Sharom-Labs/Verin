//! Recurrences for `S(n) = Σₖ F(n, k)` with a q-hypergeometric `F`, by
//! q-Zeilberger: constants `cⱼ`, free of `k`, and `G` with
//! `Σ cⱼ F(n+j, k) = G(n, k+1) - G(n, k)`.
//!
//! `qⁿ` is a parameter of the field, and a step of `n` multiplies it by `q`.
//! The identity is checked by expanding. It is not yet a recurrence for `S`:
//! adding over `low ≤ k < high` gives
//! `Σ cⱼ Σₖ F(n+j, k) = G(n, high) - G(n, low)`, and the right side is for the
//! caller, since it is about the range. `F(n, high) = 0` does not make
//! `G(n, high)` zero, because the certificate can have a pole there: for the
//! q-binomial theorem `G(n, n+1)` is not zero, and the range has to reach to
//! `n + 2`, past the last term of `F(n+1, k)`.

use verin_kernel::{Error, Integer};
use verin_polynomials::{Monomial, MultivariateIntegerPolynomial};

use super::Base;
use super::telescoping::{telescopers, telescopes};
use crate::Limit;
use crate::field::{Field, Fraction, is_work_limit};
use crate::polynomial::Polynomial;
use crate::polynomial_error;
use crate::reading::Constant;

/// A term of two indices.
#[derive(Clone, Debug)]
pub struct DoubleTerm {
    /// `F(n, k+1)/F(n, k)` as a function of `x = qᵏ`.
    pub across: Fraction<Constant>,
    /// `F(n+1, k)/F(n, k)`.
    pub along: Fraction<Constant>,
    /// Which parameter is `qⁿ`.
    pub position: usize,
}

/// `Σ cⱼ F(n+j, k) = G(n, k+1) - G(n, k)`: a recurrence for the summand, and
/// for its sum only together with the boundary terms of `G`.
#[derive(Clone, Debug, PartialEq)]
pub struct SummandRecurrence {
    /// `c₀, …, c_J`, functions of `qⁿ`; the last is not zero.
    pub coefficients: Vec<Constant>,
    /// `G(n, k)/F(n, k)`. Where it has a pole, `G` is a limit.
    pub certificate: Fraction<Constant>,
}

/// The two quotients belong to one term: a step of `k` and a step of `n`
/// can be taken in either order.
pub fn is_compatible(base: &Base<'_, '_, '_, '_>, term: &DoubleTerm) -> Result<bool, Error> {
    let f = base.functions;
    let first = f.multiply(&term.across, &base.dilate_fraction(&term.along, 1)?)?;
    let second = f.multiply(&term.along, &raised(base, &term.across, term.position)?)?;
    Ok(first == second)
}

/// What the search up to an order found.
#[derive(Clone, Debug, PartialEq)]
pub enum CreativeTelescoping {
    Found {
        recurrence: SummandRecurrence,
        /// No recurrence has a lower order; `false` where a limit stopped
        /// the search for one.
        lowest: bool,
    },
    /// There is none up to this order, for `q`, `qⁿ`, and the other
    /// parameters as indeterminates.
    Absent,
    /// None was found, and a limit stopped the search for some order.
    Undecided(Limit),
}

/// A recurrence of the lowest order that is found, at most `order`.
pub fn creative_telescoping(
    base: &Base<'_, '_, '_, '_>,
    term: &DoubleTerm,
    order: usize,
) -> Result<CreativeTelescoping, Error> {
    match search(base, term, order) {
        Err(error) if is_work_limit(&error) => Ok(CreativeTelescoping::Undecided(Limit::Work)),
        other => other,
    }
}

fn search(
    base: &Base<'_, '_, '_, '_>,
    term: &DoubleTerm,
    order: usize,
) -> Result<CreativeTelescoping, Error> {
    let f = base.functions;
    let k = f.constants;
    if term.position >= k.count || term.position == base.index {
        return Err(crate::internal(
            "the power of q is not a parameter of its own",
        ));
    }
    if !is_compatible(base, term)? {
        return Err(crate::invalid(
            "term",
            "the quotients in the two directions do not belong to one term",
        ));
    }
    let right = shifts(base, term, order)?;
    let mut stopped = false;
    for size in 1..=right.len() {
        k.check()?;
        let found = telescopers(base, &term.across, &right[..size])?;
        stopped |= found.truncated;
        for (certificate, coefficients) in found.basis {
            if k.is_zero(&coefficients[size - 1]) {
                continue;
            }
            let recurrence = SummandRecurrence {
                coefficients,
                certificate,
            };
            if !verify(base, term, &recurrence)? {
                return Err(crate::internal("a q-recurrence fails its check"));
            }
            return Ok(CreativeTelescoping::Found {
                recurrence,
                lowest: !stopped,
            });
        }
    }
    Ok(if stopped {
        CreativeTelescoping::Undecided(Limit::Degree)
    } else {
        CreativeTelescoping::Absent
    })
}

/// Whether the quotients belong to one term, the last coefficient is not
/// zero, and `Σ cⱼ F(n+j, k)/F(n, k) = ρ(x) y(q x) - y(x)`.
pub fn verify(
    base: &Base<'_, '_, '_, '_>,
    term: &DoubleTerm,
    recurrence: &SummandRecurrence,
) -> Result<bool, Error> {
    let Some(order) = recurrence.coefficients.len().checked_sub(1) else {
        return Ok(false);
    };
    if base
        .functions
        .constants
        .is_zero(&recurrence.coefficients[order])
        || !is_compatible(base, term)?
    {
        return Ok(false);
    }
    telescopes(
        base,
        &term.across,
        &shifts(base, term, order)?,
        &recurrence.certificate,
        &recurrence.coefficients,
    )
}

/// `F(n+j, k)/F(n, k)` for `j ≤ order`.
fn shifts(
    base: &Base<'_, '_, '_, '_>,
    term: &DoubleTerm,
    order: usize,
) -> Result<Vec<Fraction<Constant>>, Error> {
    let f = base.functions;
    let mut step = term.along.clone();
    let mut found = vec![f.one()];
    for j in 0..order {
        let next = f.multiply(&found[j], &step)?;
        found.push(next);
        step = raised(base, &step, term.position)?;
    }
    Ok(found)
}

/// `a` with `qⁿ` replaced by `qⁿ⁺¹`.
fn raised(
    base: &Base<'_, '_, '_, '_>,
    a: &Fraction<Constant>,
    position: usize,
) -> Result<Fraction<Constant>, Error> {
    let k = base.functions.constants;
    let side = |p: &Polynomial<Constant>| -> Result<Polynomial<Constant>, Error> {
        let mut found = Vec::with_capacity(p.coefficients().len());
        for c in p.coefficients() {
            found.push(k.polynomial_fraction(
                raised_polynomial(&c.numerator, position, base.index)?,
                raised_polynomial(&c.denominator, position, base.index)?,
            )?);
        }
        Ok(Polynomial::new(k, found))
    };
    base.functions
        .fraction(&side(&a.numerator)?, &side(&a.denominator)?)
}

fn raised_polynomial(
    p: &MultivariateIntegerPolynomial,
    position: usize,
    q: usize,
) -> Result<MultivariateIntegerPolynomial, Error> {
    let mut terms: Vec<(Monomial, Integer)> = Vec::with_capacity(p.terms().len());
    for (monomial, value) in p.terms() {
        let mut exponents = monomial.exponents().to_vec();
        exponents[q] = exponents[q]
            .checked_add(exponents[position])
            .ok_or_else(|| crate::internal("an exponent of q is too large"))?;
        terms.push((Monomial::new(exponents), value.clone()));
    }
    MultivariateIntegerPolynomial::new(p.variable_count(), p.order(), terms)
        .map_err(polynomial_error)
}

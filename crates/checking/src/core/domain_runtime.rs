//! Exact zero-set witnesses without expanding high powers of products.

use verin_arithmetic::{ArithmeticError, Rational};
use verin_execution::Run;
use verin_polynomials::{MultivariateRationalPolynomial as Q, PolynomialError};

use super::claim::{checked, factor};
use super::identity::{GaussianPolynomial as Pair, Obstruction};
use super::reading::Restrictions;

#[derive(Default)]
pub(super) struct Poles(Vec<Pair>);

impl Poles {
    pub(super) fn push(&mut self, p: Pair) {
        if (p.is_zero() || !constant(&p)) && !self.0.iter().any(|q| same(&p, q)) {
            self.0.push(p);
        }
    }

    fn contained_in(&self, other: &Self, run: &Run) -> Result<bool, ArithmeticError> {
        if self.0.is_empty() || self.0.iter().all(|p| other.0.iter().any(|q| same(p, q))) {
            return Ok(true);
        }
        let sources: Vec<_> = other.0.iter().collect();
        for p in &self.0 {
            run.check()?;
            if !sources.iter().any(|&q| same(p, q))
                && !checked(includes(&factor(p.clone()), &sources, run))?
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn agrees_with(&self, other: &Self, run: &Run) -> Result<bool, ArithmeticError> {
        Ok(self.contained_in(other, run)? && other.contained_in(self, run)?)
    }
}

pub(super) fn collect(
    r: Restrictions<Pair>,
    run: &Run,
    mut push: impl FnMut(Pair) -> Result<(), ArithmeticError>,
) -> Result<(), ArithmeticError> {
    fn visit(
        mut r: Restrictions<Pair>,
        run: &Run,
        push: &mut impl FnMut(Pair) -> Result<(), ArithmeticError>,
    ) -> Result<(), ArithmeticError> {
        loop {
            run.check()?;
            match r {
                Restrictions::Empty => return Ok(()),
                Restrictions::Both(a, b) => {
                    visit(*a, run, push)?;
                    r = *b;
                }
                Restrictions::Nonzero(p, tail) => {
                    push(p)?;
                    r = *tail;
                }
            }
        }
    }
    visit(r, run, &mut push)
}

fn same(a: &Pair, b: &Pair) -> bool {
    a.real == b.real && a.imaginary == b.imaginary
}

fn constant(p: &Pair) -> bool {
    p.real
        .leading_term()
        .is_none_or(|(m, _)| m.exponents().iter().all(|&e| e == 0))
        && p.imaginary
            .leading_term()
            .is_none_or(|(m, _)| m.exponents().iter().all(|&e| e == 0))
}

fn includes(target: &Obstruction, sources: &[&Pair], run: &Run) -> Result<bool, PolynomialError> {
    let p = &target.polynomial;
    if sources.iter().any(|q| q.is_zero()) {
        return Ok(true);
    }
    if constant(p) {
        return Ok(!p.is_zero());
    }
    if sources.is_empty() {
        return Ok(false);
    }
    if let [q] = sources {
        if target.exponent <= 4 || q.real.term_count() + q.imaginary.term_count() <= 2 {
            return super::identity::vanish_together(
                std::slice::from_ref(target),
                &[Obstruction {
                    polynomial: (*q).clone(),
                    exponent: 1,
                }],
                run,
            );
        }
    }
    power_divisible(p, sources, target.exponent, run)
}

/// Modulo a real multiple of `p`, reducing either rational coordinate
/// subtracts a multiple of `p`. For complex coefficients that real multiple
/// is `p * conjugate_coefficients(p)`. Hence divisibility of the remainder
/// is equivalent to divisibility of the full power. If the bound fails,
/// every smaller positive exponent also fails, as divisibility persists
/// under multiplication by `q`.
fn power_divisible(
    p: &Pair,
    factors: &[&Pair],
    mut n: u64,
    run: &Run,
) -> Result<bool, PolynomialError> {
    if p.is_zero() || n > 4096 {
        return Err(PolynomialError::Undecided);
    }
    let norm;
    let real_modulus = p.real.is_zero() || p.imaginary.is_zero();
    let modulus = if p.imaginary.is_zero() {
        &p.real
    } else if p.real.is_zero() {
        &p.imaginary
    } else {
        let conjugate = Pair {
            real: p.real.clone(),
            imaginary: p.imaginary.negate(),
        };
        norm = p.multiply(&conjugate, run)?.real;
        &norm
    };
    let one = Pair {
        real: Q::constant(modulus.variable_count(), modulus.order(), Rational::ONE),
        imaginary: Q::constant(modulus.variable_count(), modulus.order(), Rational::ZERO),
    };
    let mut base = one.clone();
    for q in factors {
        let q = reduce((*q).clone(), modulus, run)?;
        base = reduce(base.multiply(&q, run)?, modulus, run)?;
        if base.is_zero() {
            return Ok(true);
        }
    }
    let mut power = one;
    while n > 0 {
        if n & 1 != 0 {
            power = reduce(power.multiply(&base, run)?, modulus, run)?;
            if power.is_zero() {
                return Ok(true);
            }
        }
        n >>= 1;
        if n > 0 {
            base = reduce(base.multiply(&base, run)?, modulus, run)?;
            if base.is_zero() {
                return Ok(true);
            }
        }
    }
    if real_modulus {
        return Ok(power.is_zero());
    }
    match power.divide_exact(p, run) {
        Ok(_) => Ok(true),
        Err(PolynomialError::NotDivisible) => Ok(false),
        Err(e) => Err(e),
    }
}

fn reduce(p: Pair, modulus: &Q, run: &Run) -> Result<Pair, PolynomialError> {
    let divisors = std::slice::from_ref(modulus);
    let remainder = |x: Q| {
        if x.is_zero() {
            Ok(x)
        } else {
            x.divide_by_list(divisors, run).map(|(_, r)| r)
        }
    };
    Ok(Pair {
        real: remainder(p.real)?,
        imaginary: remainder(p.imaginary)?,
    })
}

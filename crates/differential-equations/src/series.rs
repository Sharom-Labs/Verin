//! Solutions of a linear equation as series at `x = 0`, by the method of
//! Frobenius: `xˢ Σₖ xᵏ pₖ(log x)` with polynomials `pₖ`.
//!
//! This is a method of its own, asked for by name: a truncated series is
//! not a solution, and [`residual_order`] says to which order it is one.
//! Another point `a` is reached by substituting `x + a`.
//!
//! On `xˢ p(ℓ)` with `ℓ = log x`, `x d/dx` acts as `s + ∂`, `∂ = d/dℓ`. So
//! with `L` written as `x^shift Σⱼ xʲ Pⱼ(x d/dx)`, the series is a solution
//! when `P₀(s + k + ∂) pₖ = -Σ_{j ≥ 1} Pⱼ(s + k - j + ∂) pₖ₋ⱼ` for all `k`.
//! Where `s + k` is a root of `P₀` of multiplicity `μ`, `∂^μ` splits off,
//! and the antiderivatives give the logarithms and `μ` free constants.

use verin_kernel::Error;

use crate::field::{ConstantField, Field, FunctionField, roots};
use crate::operator::{Operator, clear_denominators, falling_factorial};
use crate::polynomial::{self, Polynomial};

/// `x^exponent Σₖ xᵏ terms[k](log x)`, up to a term beyond the last one.
#[derive(Clone, Debug)]
pub struct SeriesSolution<E> {
    pub exponent: E,
    pub terms: Vec<Polynomial<E>>,
}

#[derive(Clone, Debug)]
pub struct SeriesSolutions<E> {
    /// Independent: the first terms differ.
    pub solutions: Vec<SeriesSolution<E>>,
    /// `x = 0` is an ordinary or a regular singular point: every series
    /// converges up to the next singular point. At an irregular one it is a
    /// formal solution, and there are fewer than the order.
    pub regular: bool,
    /// Some exponents are not in the field of constants.
    pub outside_field: bool,
}

type Recurrence<E> = (Vec<Polynomial<E>>, i64);

/// `P₀, P₁, …` and the shift, for polynomial coefficients.
fn recurrence<K: Field>(
    k: &K,
    coefficients: &[Polynomial<K::Element>],
) -> Result<Recurrence<K::Element>, Error> {
    // c xᵐ Dⁱ = c xᵐ⁻ⁱ θ(θ - 1)⋯(θ - i + 1)
    let mut shift = i64::MAX;
    for (order, a) in coefficients.iter().enumerate() {
        if let Some(low) = a.coefficients().iter().position(|c| !k.is_zero(c)) {
            shift = shift.min(low as i64 - order as i64);
        }
    }
    if shift == i64::MAX {
        return Err(crate::internal("the zero operator has no series"));
    }
    let mut steps: Vec<Polynomial<K::Element>> = Vec::new();
    for (order, a) in coefficients.iter().enumerate() {
        let factorial = falling_factorial(k, order)?;
        for (power, c) in a.coefficients().iter().enumerate() {
            if k.is_zero(c) {
                continue;
            }
            let step = (power as i64 - order as i64 - shift) as usize;
            if steps.len() <= step {
                steps.resize(step + 1, Polynomial::zero());
            }
            let term = polynomial::scale(k, &factorial, c)?;
            steps[step] = polynomial::add(k, &steps[step], &term)?;
        }
    }
    Ok((steps, shift))
}

/// `P(at + ∂) p`.
fn act<K: Field>(
    k: &K,
    operator: &Polynomial<K::Element>,
    at: &K::Element,
    p: &Polynomial<K::Element>,
) -> Result<Polynomial<K::Element>, Error> {
    let shifted = polynomial::translate(k, operator, at)?;
    let mut sum = Polynomial::zero();
    let mut derivative = p.clone();
    for c in shifted.coefficients() {
        if derivative.is_zero() {
            break;
        }
        sum = polynomial::add(k, &sum, &polynomial::scale(k, &derivative, c)?)?;
        derivative = polynomial::derivative(k, &derivative)?;
    }
    Ok(sum)
}

/// A `p` with `P(at + ∂) p = right`, without the terms the equation leaves
/// free.
fn invert<K: Field>(
    k: &K,
    operator: &Polynomial<K::Element>,
    at: &K::Element,
    right: &Polynomial<K::Element>,
) -> Result<Polynomial<K::Element>, Error> {
    let shifted = polynomial::translate(k, operator, at)?;
    let Some(multiplicity) = shifted.coefficients().iter().position(|c| !k.is_zero(c)) else {
        return Err(crate::internal("the indicial polynomial is zero"));
    };
    let tail = &shifted.coefficients()[multiplicity..];
    let inverse = k.inverse(&tail[0])?;
    // (c₀ + c₁ ∂ + …) q = right, from the highest power down.
    let mut q = Polynomial::zero();
    let mut rest = right.clone();
    while let Some(degree) = rest.degree() {
        let c = k.multiply(&rest.leading_coefficient(k), &inverse)?;
        let term = Polynomial::monomial(k, c, degree);
        let mut image = Polynomial::zero();
        let mut derivative = term.clone();
        for c in tail {
            if derivative.is_zero() {
                break;
            }
            image = polynomial::add(k, &image, &polynomial::scale(k, &derivative, c)?)?;
            derivative = polynomial::derivative(k, &derivative)?;
        }
        q = polynomial::add(k, &q, &term)?;
        rest = polynomial::subtract(k, &rest, &image)?;
    }
    for _ in 0..multiplicity {
        q = polynomial::antiderivative(k, &q)?;
    }
    Ok(q)
}

/// The series solutions at `x = 0` with `count` terms each.
pub fn series_solutions<K: ConstantField>(
    f: &FunctionField<'_, K>,
    operator: &Operator<K::Element>,
    count: usize,
) -> Result<SeriesSolutions<K::Element>, Error> {
    let k = f.constants;
    let (coefficients, _) = clear_denominators(f, operator)?;
    let (steps, _) = recurrence(k, &coefficients)?;
    let indicial = &steps[0];
    let regular = indicial.degree() == Some(operator.order());
    let (exponents, outside_field) = if indicial.degree_or_zero() == 0 {
        (Vec::new(), false)
    } else {
        roots(k, indicial)?
    };
    let mut solutions = Vec::new();
    for exponent in exponents {
        let linear = Polynomial::new(k, vec![k.negate(&exponent)?, k.one()]);
        let (multiplicity, _) = polynomial::valuation(k, indicial, &linear)?;
        for power in 0..multiplicity {
            let mut terms = vec![Polynomial::monomial(k, k.one(), power)];
            for index in 1..count {
                k.check()?;
                let mut right = Polynomial::zero();
                for (step, p) in steps.iter().enumerate().skip(1).take(index) {
                    let back = index - step;
                    let at = k.add(&exponent, &k.integer(back as i64)?)?;
                    right = polynomial::subtract(k, &right, &act(k, p, &at, &terms[back])?)?;
                }
                let at = k.add(&exponent, &k.integer(index as i64)?)?;
                terms.push(invert(k, indicial, &at, &right)?);
            }
            solutions.push(SeriesSolution {
                exponent: exponent.clone(),
                terms,
            });
        }
    }
    Ok(SeriesSolutions {
        solutions,
        regular,
        outside_field,
    })
}

/// Puts a truncated series into the equation with cleared denominators, by
/// the rules for derivatives alone: the order of the first term of the
/// result beyond that of `xˢ⁺ˢʰⁱᶠᵗ`, or `None` when the result is zero. At
/// least the number of terms for a right series.
pub fn residual_order<K: ConstantField>(
    f: &FunctionField<'_, K>,
    operator: &Operator<K::Element>,
    series: &SeriesSolution<K::Element>,
) -> Result<Option<usize>, Error> {
    let k = f.constants;
    let (coefficients, _) = clear_denominators(f, operator)?;
    let (_, shift) = recurrence(k, &coefficients)?;
    let order = operator.order() as i64;
    // sums[i]: the coefficient of x^(s + i - order), a polynomial in log x.
    let mut sums: Vec<Polynomial<K::Element>> = Vec::new();
    for (index, p) in series.terms.iter().enumerate() {
        let mut derivative = p.clone();
        for (n, a) in coefficients.iter().enumerate() {
            if n > 0 {
                // (xᵗ p(ℓ))' = xᵗ⁻¹ (t p + p')
                let t = k.integer(index as i64 - n as i64 + 1)?;
                let t = k.add(&series.exponent, &t)?;
                let slope = polynomial::derivative(k, &derivative)?;
                let scaled = polynomial::scale(k, &derivative, &t)?;
                derivative = polynomial::add(k, &scaled, &slope)?;
            }
            for (power, c) in a.coefficients().iter().enumerate() {
                let position = (index as i64 - n as i64 + power as i64 + order) as usize;
                if sums.len() <= position {
                    sums.resize(position + 1, Polynomial::zero());
                }
                let term = polynomial::scale(k, &derivative, c)?;
                sums[position] = polynomial::add(k, &sums[position], &term)?;
            }
        }
    }
    let first = sums.iter().position(|sum| !sum.is_zero());
    Ok(first.map(|first| (first as i64 - order - shift).max(0) as usize))
}

//! Cancel directions along which the polynomial is constant. When all
//! partial derivatives are constant multiples of the first, a unimodular
//! triangular coordinate change reduces factoring to one variable.

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::{MultivariateIntegerFactorization, MultivariateIrreducibilityEvidence, compare};
use crate::{IntegerPolynomial, Monomial, MultivariateIntegerPolynomial, PolynomialError};

pub(super) fn try_split(
    input: &MultivariateIntegerPolynomial,
    order: crate::MonomialOrder,
    run: &Run,
) -> Result<Option<MultivariateIntegerFactorization>, PolynomialError> {
    if input.terms().len() < 16 {
        return Ok(None);
    }
    let Some((monomial, leading)) = input.leading_term() else {
        return Ok(None);
    };
    let degree = monomial.exponents()[0];
    if !(2..=256).contains(&degree) || monomial.total_degree() != u64::from(degree) {
        return Ok(None);
    }
    let count = input.variable_count();
    let mut weights = vec![Integer::ZERO; count];
    weights[0] = Integer::ONE;
    let scale = leading.multiply(&Integer::from_u64(u64::from(degree)), run)?;
    // In F(x0 + w1*x1 + ...) the coefficients of x0^(d-1)*xi give wi
    // after division by d*lc(F). Only try an integral triangular change.
    for (m, c) in &input.terms()[1..] {
        let e = m.exponents();
        if e[0] < degree - 1 {
            break;
        }
        if e[0] == degree - 1 && m.total_degree() == u64::from(degree) {
            let i = e[1..]
                .iter()
                .position(|&x| x == 1)
                .expect("degree one in other variables")
                + 1;
            let (weight, remainder) = c.divide_floor(&scale, run)?;
            if !remainder.is_zero() {
                return Ok(None);
            }
            weights[i] = weight;
        }
    }
    if weights.iter().any(Integer::is_zero) {
        return Ok(None);
    }
    for (i, weight) in weights.iter().enumerate().skip(1) {
        if !proportional(input, i, weight, run)? {
            return Ok(None);
        }
    }
    // In coordinates t=x0+sum(wi*xi), xi, the verified identities give
    // zero derivatives in every coordinate except t. In characteristic
    // zero the polynomial is therefore its restriction F(t,0,...,0).
    let mut coeffs = vec![Integer::ZERO; degree as usize + 1];
    for (m, c) in input.terms() {
        let e = m.exponents()[0];
        if m.total_degree() == u64::from(e) {
            coeffs[e as usize] = c.clone();
        }
    }
    let restricted = IntegerPolynomial::new(coeffs);
    let factored = restricted.factor(run)?;
    if !factored.check(&restricted, run)? {
        return Ok(None);
    }
    let point = vec![Integer::ZERO; count];
    let evaluation = |evidence| MultivariateIrreducibilityEvidence::Evaluation {
        variable: 0,
        point: point.clone(),
        evidence,
    };
    if factored.factors.len() == 1 && factored.content == Integer::ONE && factored.factors[0].1 == 1
    {
        return Ok(Some(MultivariateIntegerFactorization {
            content: Integer::ONE,
            factors: vec![(input.with_order(order), 1)],
            evidence: factored.evidence.into_iter().map(evaluation).collect(),
        }));
    }
    let line = MultivariateIntegerPolynomial::new(
        count,
        order,
        weights
            .into_iter()
            .enumerate()
            .map(|(i, w)| (Monomial::variable(count, i).expect("existing variable"), w))
            .collect(),
    )?;
    let mut factors = Vec::new();
    for ((factor, multiplicity), evidence) in factored.factors.into_iter().zip(factored.evidence) {
        // Substitute back in the exact checked factorization of F(t,0).
        let mut mapped = MultivariateIntegerPolynomial::zero(count, order);
        for coefficient in factor.coefficients().iter().rev() {
            run.check()?;
            mapped = mapped
                .multiply(&line, run)?
                .add(&MultivariateIntegerPolynomial::constant(
                    count,
                    order,
                    coefficient.clone(),
                ))?;
        }
        factors.push(((mapped, multiplicity), evaluation(evidence)));
    }
    factors.sort_by(|a, b| compare(&a.0.0, &b.0.0));
    let (factors, evidence) = factors.into_iter().unzip();
    Ok(Some(MultivariateIntegerFactorization {
        content: factored.content,
        factors,
        evidence,
    }))
}

fn proportional(
    f: &MultivariateIntegerPolynomial,
    variable: usize,
    weight: &Integer,
    run: &Run,
) -> Result<bool, PolynomialError> {
    // Differentiating in a fixed variable preserves the order of the
    // surviving terms. Compare streams without constructing monomials.
    let mut first = f.terms().iter().filter(|(m, _)| m.exponents()[0] > 0);
    let mut other = f
        .terms()
        .iter()
        .filter(|(m, _)| m.exponents()[variable] > 0);
    let unit = *weight == Integer::ONE;
    let mut index = 0usize;
    loop {
        if index.is_multiple_of(128) {
            run.check()?;
        }
        index += 1;
        match (first.next(), other.next()) {
            (None, None) => return Ok(true),
            (Some((a, ac)), Some((b, bc))) => {
                let (a, b) = (a.exponents(), b.exponents());
                if !a.iter().zip(b).enumerate().all(|(i, (&p, &q))| match i {
                    0 => p - 1 == q,
                    i if i == variable => p == q - 1,
                    _ => p == q,
                }) {
                    return Ok(false);
                }
                let (p, q) = (a[0], b[variable]);
                if unit && p == q {
                    if ac != bc {
                        return Ok(false);
                    }
                } else if unit && let (Some(ac), Some(bc)) = (ac.to_i64(), bc.to_i64()) {
                    if i128::from(ac) * i128::from(p) != i128::from(bc) * i128::from(q) {
                        return Ok(false);
                    }
                } else {
                    let left = ac.multiply(&Integer::from_u64(u64::from(p)), run)?;
                    let left = if unit {
                        left
                    } else {
                        left.multiply(weight, run)?
                    };
                    if left != bc.multiply(&Integer::from_u64(u64::from(q)), run)? {
                        return Ok(false);
                    }
                }
            }
            _ => return Ok(false),
        }
    }
}

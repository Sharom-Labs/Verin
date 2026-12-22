//! Cancel directions along which the polynomial is constant. When all
//! partial derivatives are constant multiples of the first, a unimodular
//! triangular coordinate change reduces polynomial operations to one variable.

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::super::integer::sort_terms;
use super::{MultivariateIntegerFactorization, MultivariateIrreducibilityEvidence, compare};
use crate::{IntegerPolynomial, Monomial, MultivariateIntegerPolynomial, PolynomialError};

mod center;

pub(super) fn try_split(
    input: &MultivariateIntegerPolynomial,
    order: crate::MonomialOrder,
    run: &Run,
) -> Result<Option<MultivariateIntegerFactorization>, PolynomialError> {
    let Some((weights, restricted)) = project(input, run)? else {
        return Ok(None);
    };
    let degree = restricted.degree().unwrap_or(0);
    let count = weights.len();
    let centered = center::center(&restricted, &weights, run)?;
    let (polynomial, point, undo_shift) = match &centered {
        Some(centered) => (
            &centered.polynomial,
            centered.point.clone(),
            Some(centered.offset.negate()),
        ),
        None => (&restricted, vec![Integer::ZERO; count], None),
    };
    let factored = polynomial.factor(run)?;
    if !factored.check(polynomial, run)? {
        return Ok(None);
    }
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
    let expansion = if degree >= 16 && count <= 16 {
        let width = factored
            .factors
            .iter()
            .filter_map(|(p, _)| p.degree())
            .max()
            .unwrap_or(0);
        Some(Substitution::new(&weights, width, order, run)?)
    } else {
        None
    };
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
        // Undo the translation before lifting. Specializing to `point`
        // then recovers the exact univariate factor just used as evidence.
        let factor = match &undo_shift {
            Some(offset) => center::translate(&factor, offset, run)?,
            None => factor,
        };
        let mapped =
            if let Some(expansion) = &expansion {
                expansion.expand(&factor, run)?
            } else {
                let mut mapped = MultivariateIntegerPolynomial::zero(count, order);
                for coefficient in factor.coefficients().iter().rev() {
                    run.check()?;
                    mapped = mapped.multiply(&line, run)?.add(
                        &MultivariateIntegerPolynomial::constant(count, order, coefficient.clone()),
                    )?;
                }
                mapped
            };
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
                } else if unit
                    && let (Some(ac), Some(bc)) = (ac.to_i128(), bc.to_i128())
                    && let (Some(lhs), Some(rhs)) =
                        (ac.checked_mul(i128::from(p)), bc.checked_mul(i128::from(q)))
                {
                    if lhs != rhs {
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

/// Expand by total degree. Horner substitution revisits every lower degree
/// after each multiply by the line. A multinomial tree visits each emitted
/// monomial once, including when many of the univariate coefficients vanish.
struct Substitution {
    binomial: Vec<Vec<Integer>>,
    powers: Vec<Vec<Integer>>,
    order: crate::MonomialOrder,
}

impl Substitution {
    fn new(
        weights: &[Integer],
        degree: usize,
        order: crate::MonomialOrder,
        run: &Run,
    ) -> Result<Self, PolynomialError> {
        let mut binomial = vec![vec![Integer::ONE]];
        for d in 1..=degree {
            run.check()?;
            let before = &binomial[d - 1];
            let mut row = Vec::with_capacity(d + 1);
            row.push(Integer::ONE);
            row.extend(before.windows(2).map(|pair| pair[0].add(&pair[1])));
            row.push(Integer::ONE);
            binomial.push(row);
        }
        let mut powers = Vec::with_capacity(weights.len());
        for weight in weights {
            let mut row = vec![Integer::ONE];
            for d in 0..degree {
                run.check()?;
                row.push(row[d].multiply(weight, run)?);
            }
            powers.push(row);
        }
        Ok(Self {
            binomial,
            powers,
            order,
        })
    }

    fn expand(
        &self,
        p: &IntegerPolynomial,
        run: &Run,
    ) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
        let count = self.powers.len();
        let mut terms = Vec::new();
        let mut exponents = vec![0; count];
        if self.order == crate::MonomialOrder::Lexicographic
            && count >= 3
            && let Some(degree) = p.degree().filter(|&degree| degree >= 16)
        {
            let tails = self.tails(p, degree, run)?;
            self.emit_lex(
                &tails,
                (0, 0),
                &Integer::ONE,
                &mut exponents,
                &mut terms,
                run,
            )?;
            return Ok(MultivariateIntegerPolynomial::from_sorted_terms(
                count, self.order, terms,
            ));
        }
        for (degree, coefficient) in p.coefficients().iter().enumerate() {
            if !coefficient.is_zero() {
                self.emit(degree, 0, coefficient, &mut exponents, &mut terms, run)?;
            }
        }
        // Each tuple of exponents occurs once; no coefficient merging is needed.
        sort_terms(&mut terms, self.order);
        Ok(MultivariateIntegerPolynomial::from_sorted_terms(
            count, self.order, terms,
        ))
    }

    /// At prefix degree k, a term of total degree d has the remaining
    /// coefficient a_d * binomial(d,k) * w_last^(d-k), before the
    /// prefix's multinomial coefficient and weights are applied.
    fn tails(
        &self,
        p: &IntegerPolynomial,
        degree: usize,
        run: &Run,
    ) -> Result<Vec<Vec<(u32, Integer)>>, PolynomialError> {
        let last = self.powers.last().expect("nonempty linear form");
        let mut tails = vec![Vec::new(); degree + 1];
        for (d, a) in p.coefficients().iter().enumerate().rev() {
            if !a.is_zero() {
                run.check()?;
                for (k, tail) in tails[..=d].iter_mut().enumerate() {
                    let c = a
                        .multiply(&self.binomial[d][k], run)?
                        .multiply(&last[d - k], run)?;
                    tail.push(((d - k) as u32, c));
                }
            }
        }
        Ok(tails)
    }

    /// Emit exponent vectors in decreasing lexicographic order. Each
    /// prefix is shared by all the nonzero total degrees that extend it.
    fn emit_lex(
        &self,
        tails: &[Vec<(u32, Integer)>],
        prefix: (usize, usize),
        scale: &Integer,
        exponents: &mut [u32],
        terms: &mut Vec<(Monomial, Integer)>,
        run: &Run,
    ) -> Result<(), PolynomialError> {
        let (var, k) = prefix;
        if var + 1 == exponents.len() {
            for (last, term) in &tails[k] {
                if terms.len().is_multiple_of(128) {
                    run.check()?;
                }
                exponents[var] = *last;
                terms.push((Monomial::from_slice(exponents), scale.multiply(term, run)?));
            }
        } else {
            for exponent in (0..tails.len() - k).rev() {
                exponents[var] = exponent as u32;
                let d = k + exponent;
                let scale = scale
                    .multiply(&self.binomial[d][k], run)?
                    .multiply(&self.powers[var][exponent], run)?;
                self.emit_lex(tails, (var + 1, d), &scale, exponents, terms, run)?;
            }
        }
        Ok(())
    }

    fn emit(
        &self,
        degree: usize,
        variable: usize,
        coefficient: &Integer,
        exponents: &mut [u32],
        terms: &mut Vec<(Monomial, Integer)>,
        run: &Run,
    ) -> Result<(), PolynomialError> {
        if variable + 1 == exponents.len() {
            if terms.len().is_multiple_of(128) {
                run.check()?;
            }
            exponents[variable] = degree as u32;
            let coefficient = coefficient.multiply(&self.powers[variable][degree], run)?;
            terms.push((Monomial::from_slice(exponents), coefficient));
        } else {
            for exponent in 0..=degree {
                exponents[variable] = exponent as u32;
                let coefficient = coefficient
                    .multiply(&self.binomial[degree][exponent], run)?
                    .multiply(&self.powers[variable][exponent], run)?;
                self.emit(
                    degree - exponent,
                    variable + 1,
                    &coefficient,
                    exponents,
                    terms,
                    run,
                )?;
            }
        }
        Ok(())
    }
}

type Poly = MultivariateIntegerPolynomial;
type Gcd = (Poly, Poly, Poly);

/// Multiply the exact restrictions only after both inputs are proved to
/// depend on the same coordinate. Lifting their product is exact because
/// substitution is a ring homomorphism.
pub(in crate::multivariate) fn try_multiply(
    a: &Poly,
    b: &Poly,
    run: &Run,
) -> Result<Option<Poly>, PolynomialError> {
    const MIN_TERM_PRODUCTS: usize = 1 << 20;
    if !(2..=16).contains(&a.variable_count())
        || a.terms().len().saturating_mul(b.terms().len()) < MIN_TERM_PRODUCTS
    {
        return Ok(None);
    }
    let da = a.terms()[0].0.exponents()[0] as usize;
    let db = b.terms()[0].0.exponents()[0] as usize;
    if !(2..=256).contains(&da) || !(2..=256).contains(&db) {
        return Ok(None);
    }
    let degree = da + db;
    // Do not build a dense lift when the ambient box could be very wide.
    let mut terms = 1;
    for i in 1..=a.variable_count() {
        terms = terms * (degree + i) / i;
        if terms > 1 << 17 {
            return Ok(None);
        }
    }
    let Some((weights, left)) = project(a, run)? else {
        return Ok(None);
    };
    let Some((other_weights, right)) = project(b, run)? else {
        return Ok(None);
    };
    if weights != other_weights {
        return Ok(None);
    }
    let product = left.multiply(&right, run)?;
    let substitution = Substitution::new(&weights, degree, a.order(), run)?;
    Ok(Some(substitution.expand(&product, run)?))
}

/// GCD and exact cofactors in a common integral linear coordinate. The
/// triangular coordinate change is an automorphism over the integers;
/// extra coordinate variables cannot occur in factors of a univariate
/// polynomial since their degrees add in a product.
pub(in crate::multivariate) fn try_gcd(
    a: &Poly,
    b: &Poly,
    run: &Run,
) -> Result<Option<Gcd>, PolynomialError> {
    if a.variable_count() > 16 {
        return Ok(None);
    }
    let Some((weights, left)) = project(a, run)? else {
        return Ok(None);
    };
    let Some((other_weights, right)) = project(b, run)? else {
        return Ok(None);
    };
    if weights != other_weights {
        return Ok(None);
    }
    let (g, l, r) = left.gcd(&right, run)?;
    if g.coefficients() == [Integer::ONE] {
        let one = Poly::constant(a.variable_count(), a.order(), Integer::ONE);
        return Ok(Some((one, a.clone(), b.clone())));
    }
    let degree = [&g, &l, &r]
        .iter()
        .filter_map(|p| p.degree())
        .max()
        .unwrap_or(0);
    // The lifted cofactors can be denser than the inputs when their
    // product has cancellations. Bound the number of generated terms.
    let mut terms = 1;
    for i in 1..=weights.len() {
        terms = terms * (degree + i) / i;
        if terms > 1 << 17 {
            return Ok(None);
        }
    }
    let substitution = Substitution::new(&weights, degree, a.order(), run)?;
    Ok(Some((
        substitution.expand(&g, run)?,
        substitution.expand(&l, run)?,
        substitution.expand(&r, run)?,
    )))
}

fn project(
    input: &MultivariateIntegerPolynomial,
    run: &Run,
) -> Result<Option<(Vec<Integer>, IntegerPolynomial)>, PolynomialError> {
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
    Ok(Some((weights, restricted)))
}

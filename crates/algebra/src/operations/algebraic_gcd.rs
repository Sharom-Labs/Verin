//! Univariate Euclid with an exact algebraic coefficient. Work in
//! Q[t]/(t^k - q) for a numeric root, instead of treating t as a second
//! indeterminate unrelated to its radicand. The modulus need not be
//! minimal: only invert units, which remain nonzero at the actual root.

use verin_kernel::{Ctx, Error, ErrorKind, Expr, Rational};
use verin_polynomials::{
    Monomial, MonomialOrder, MultivariateRationalPolynomial, RationalPolynomial as Coefficient,
};

use crate::convert::{Generators, to_expression, to_polynomial};
use crate::error::from_polynomial;
use crate::ring::NumericRoot;

type Polynomial = Vec<Coefficient>;
const MAX_EXTENSION: usize = 32;
const MAX_DEGREE: usize = 512;

/// With a monomial operand, the GCD depends only on the support of the
/// two polynomials. A coefficient with exactly one radical monomial is
/// nonzero without needing relations between different radicals.
fn monomial_gcd(
    ctx: &Ctx<'_>,
    generators: &Generators,
    roots: &[NumericRoot],
    left: Expr,
    right: Expr,
) -> Result<Option<Expr>, Error> {
    let read = |e| crate::ring::reduce_roots(ctx, to_polynomial(ctx, generators, e)?, roots);
    let a = read(left)?;
    let b = read(right)?;
    if a.terms().len() != 1 && b.terms().len() != 1 {
        return Ok(None);
    }
    let minima = |p: &MultivariateRationalPolynomial| -> Result<_, Error> {
        let mut support = std::collections::BTreeSet::new();
        let mut minimum: Option<Vec<u32>> = None;
        for (term, _) in p.terms() {
            ctx.check()?;
            let mut exponents = term.exponents().to_vec();
            for root in roots {
                exponents[root.index] = 0;
            }
            if !support.insert(exponents.clone()) {
                // Two radical products contribute to the same coefficient.
                // They might cancel in their actual algebraic extension.
                return Ok(None);
            }
            if let Some(current) = &mut minimum {
                for (value, exponent) in current.iter_mut().zip(exponents) {
                    *value = (*value).min(exponent);
                }
            } else {
                minimum = Some(exponents);
            }
        }
        Ok(Some(minimum))
    };
    let (Some(a), Some(b)) = (minima(&a)?, minima(&b)?) else {
        return Ok(None);
    };
    let exponents = match (a, b) {
        (Some(a), Some(b)) => a.into_iter().zip(b).map(|(a, b)| a.min(b)).collect(),
        (Some(only), None) | (None, Some(only)) => only,
        (None, None) => unreachable!("one operand is a nonzero monomial"),
    };
    let result = MultivariateRationalPolynomial::new(
        generators.count(),
        MonomialOrder::Lexicographic,
        vec![(Monomial::new(exponents), Rational::ONE)],
        ctx.run(),
    )
    .map_err(from_polynomial)?;
    to_expression(ctx, generators, &result).map(Some)
}

pub(super) fn gcd(
    ctx: &Ctx<'_>,
    generators: &Generators,
    roots: &[NumericRoot],
    left: Expr,
    right: Expr,
) -> Result<Expr, Error> {
    let [root] = roots else {
        return monomial_gcd(ctx, generators, roots, left, right)?.ok_or_else(undecided);
    };
    let degree = root.order as usize;
    if generators.count() > 2 || degree > MAX_EXTENSION {
        return monomial_gcd(ctx, generators, roots, left, right)?.ok_or_else(undecided);
    }
    let mut modulus = vec![Rational::ZERO; degree + 1];
    modulus[0] = root.value.negate();
    modulus[degree] = Rational::ONE;
    let field = Field {
        ctx,
        modulus: Coefficient::new(modulus),
    };
    let variable = (generators.count() == 2).then(|| 1 - root.index);
    let read = |expression| -> Result<Option<Polynomial>, Error> {
        let polynomial = to_polynomial(ctx, generators, expression)?;
        let mut coefficients = Vec::<Vec<Rational>>::new();
        for (monomial, c) in polynomial.terms() {
            ctx.check()?;
            let exponents = monomial.exponents();
            let x = variable.map_or(0, |i| exponents[i] as usize);
            if x > MAX_DEGREE {
                return Ok(None);
            }
            let power = exponents[root.index];
            let q = root.value.power(i64::from(power / root.order), ctx.run())?;
            let key = (power % root.order) as usize;
            if coefficients.len() <= x {
                coefficients.resize_with(x + 1, Vec::new);
            }
            let row = &mut coefficients[x];
            if row.len() <= key {
                row.resize(key + 1, Rational::ZERO);
            }
            row[key] = row[key].add(&c.multiply(&q, ctx.run())?, ctx.run())?;
        }
        let mut coefficients: Polynomial = coefficients.into_iter().map(Coefficient::new).collect();
        trim(&mut coefficients);
        Ok(Some(coefficients))
    };
    let (Some(mut a), Some(mut b)) = (read(left)?, read(right)?) else {
        return monomial_gcd(ctx, generators, roots, left, right)?.ok_or_else(undecided);
    };
    while !b.is_empty() {
        ctx.check()?;
        let r = field.remainder(a, &b)?;
        (a, b) = (b, r);
    }
    if let Some(leading) = a.last() {
        let inverse = field.inverse(leading)?;
        for c in &mut a {
            *c = field.multiply(c, &inverse)?;
        }
    }
    let mut terms = Vec::new();
    for (x, coefficient) in a.into_iter().enumerate() {
        for (t, c) in coefficient.coefficients().iter().enumerate() {
            if c.is_zero() {
                continue;
            }
            let mut exponents = vec![0; generators.count()];
            exponents[root.index] = t as u32;
            if let Some(variable) = variable {
                exponents[variable] = x as u32;
            }
            terms.push((Monomial::new(exponents), c.clone()));
        }
    }
    let polynomial = MultivariateRationalPolynomial::new(
        generators.count(),
        MonomialOrder::Lexicographic,
        terms,
        ctx.run(),
    )
    .map_err(from_polynomial)?;
    to_expression(ctx, generators, &polynomial)
}

struct Field<'a, 'w> {
    ctx: &'a Ctx<'w>,
    modulus: Coefficient,
}

impl Field<'_, '_> {
    fn multiply(&self, left: &Coefficient, right: &Coefficient) -> Result<Coefficient, Error> {
        let run = self.ctx.run();
        let product = left.multiply(right, run)?;
        Ok(product
            .divide_with_remainder(&self.modulus, run)
            .map_err(from_polynomial)?
            .1)
    }

    fn inverse(&self, value: &Coefficient) -> Result<Coefficient, Error> {
        let run = self.ctx.run();
        let (mut a, mut b) = (self.modulus.clone(), value.clone());
        let (mut u, mut v) = (Coefficient::zero(), Coefficient::constant(Rational::ONE));
        while !b.is_zero() {
            run.check()?;
            let (q, r) = a.divide_with_remainder(&b, run).map_err(from_polynomial)?;
            let w = u.subtract(&q.multiply(&v, run)?, run)?;
            (a, b) = (b, r);
            (u, v) = (v, w);
        }
        if a.degree() != Some(0) {
            return Err(undecided());
        }
        Ok(u.scale(&a.leading_coefficient().reciprocal()?, run)?)
    }

    fn remainder(
        &self,
        mut dividend: Polynomial,
        divisor: &[Coefficient],
    ) -> Result<Polynomial, Error> {
        if dividend.len() < divisor.len() {
            return Ok(dividend);
        }
        let inverse = self.inverse(divisor.last().expect("nonzero divisor"))?;
        while dividend.len() >= divisor.len() {
            self.ctx.check()?;
            let offset = dividend.len() - divisor.len();
            let factor = self.multiply(&dividend.pop().expect("nonzero dividend"), &inverse)?;
            for (entry, c) in dividend[offset..].iter_mut().zip(divisor) {
                *entry = entry.subtract(&self.multiply(c, &factor)?, self.ctx.run())?;
            }
            trim(&mut dividend);
        }
        Ok(dividend)
    }
}

fn trim(p: &mut Polynomial) {
    while p.last().is_some_and(Coefficient::is_zero) {
        p.pop();
    }
}

pub(super) fn undecided() -> Error {
    Error::new(
        ErrorKind::PrecisionNotReached,
        "could not determine the polynomial gcd in the algebraic coefficient field",
    )
}

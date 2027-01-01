//! Exact decision for a proposed shape basis `{c_i x_i - P_i(t), h(t)}`.
//!
//! Its leading monomials `x_1, …, x_{n-1}, t^D` are pairwise coprime, so
//! it is a Gröbner basis of the ideal `J` it generates (Buchberger's first
//! criterion), reduced because every tail is a polynomial in `t` of degree
//! below `D`, and `dim Q[x]/J = D`. If every generator of `I` reduces to
//! zero, `I ⊆ J`; with `dim Q[x]/I = D` from the certified source basis,
//! the surjection `Q[x]/I → Q[x]/J` between spaces of equal finite
//! dimension is an isomorphism, so `I = J`.
//!
//! Reducing a generator `f` substitutes `x_i = Q_i(t)/L` (`L` the least
//! common multiple of the `c_i`) and divides by `h`: with `d` the largest
//! degree of `f` in `x_1, …, x_{n-1}`, `L^d f(Q/L, t)` is an integer
//! polynomial, and `h` (primitive) divides it over `Q[t]` exactly when it
//! does over `Z[t]` (Gauss's lemma).

use std::collections::HashMap;

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;

use crate::{IntegerPolynomial, PolynomialError};

use super::super::super::sparse::Sparse;
use super::super::Basis;

pub(super) fn basis(
    candidate: &[Rational],
    generators: &[Sparse<Integer>],
    width: usize,
    dimension: usize,
    run: &Run,
) -> Result<Option<Basis>, PolynomialError> {
    let variables = width - 1;
    let basis = super::integer_rows(candidate, variables, dimension, width, run)?;
    let (h, others) = basis.split_last().expect("at least one variable");
    let h = univariate(h, width - 1, None);
    if h.degree() != Some(dimension) {
        return Ok(None);
    }
    let mut leads = Vec::with_capacity(others.len());
    let mut tails = Vec::with_capacity(others.len());
    for (j, g) in others.iter().enumerate() {
        debug_assert_eq!(g.leading()[j + 1], 1);
        leads.push(g.coefficients[0].clone());
        tails.push(univariate(g, width - 1, Some(1)).negate());
    }
    let mut common = Integer::ONE;
    for c in &leads {
        let gcd = common.gcd(c, run)?;
        common = common.divide_floor(&gcd, run)?.0.multiply(c, run)?;
    }
    let mut values = Vec::with_capacity(tails.len());
    for (c, tail) in leads.iter().zip(&tails) {
        values.push(tail.scale(&common.divide_floor(c, run)?.0, run)?);
    }
    let mut products = Products {
        values: &values,
        memo: HashMap::new(),
        run,
    };
    for f in generators {
        run.check()?;
        let degree = (0..f.len())
            .map(|i| total_degree(&f.row(i)[1..width - 1]))
            .max()
            .unwrap_or(0);
        let mut total = IntegerPolynomial::zero();
        for i in 0..f.len() {
            let row = f.row(i);
            let partial = total_degree(&row[1..width - 1]);
            let product = products.of(&row[1..width - 1])?;
            let scale = f.coefficients[i].multiply(&power(&common, degree - partial, run)?, run)?;
            let term = product.scale(&scale, run)?.shift(row[width - 1] as usize);
            total = total.add(&term);
        }
        match total.divide_exact(&h, run) {
            Ok(_) => {}
            Err(PolynomialError::NotDivisible) => return Ok(None),
            Err(error) => return Err(error),
        }
    }
    Ok(Some(basis))
}

/// The polynomial in the last variable formed by the terms of `g` after
/// `skip` leading terms (`None`: all of them).
fn univariate(g: &Sparse<Integer>, last: usize, skip: Option<usize>) -> IntegerPolynomial {
    let start = skip.unwrap_or(0);
    let degree = (start..g.len()).map(|i| g.row(i)[last]).max().unwrap_or(0);
    let mut coefficients = vec![Integer::ZERO; degree as usize + 1];
    for i in start..g.len() {
        coefficients[g.row(i)[last] as usize] = g.coefficients[i].clone();
    }
    IntegerPolynomial::new(coefficients)
}

/// The total degree of `exponents`. A loop rather than `Iterator::sum`:
/// development builds share generic instances across crates, and an
/// exported `sum::<u32>` instance stops callers elsewhere from inlining
/// their own.
fn total_degree(exponents: &[u32]) -> u32 {
    let mut total = 0;
    for &e in exponents {
        total += e;
    }
    total
}

fn power(base: &Integer, exponent: u32, run: &Run) -> Result<Integer, PolynomialError> {
    let mut result = Integer::ONE;
    for _ in 0..exponent {
        result = result.multiply(base, run)?;
    }
    Ok(result)
}

/// Products `Π Q_i^{e_i}`, each built from a smaller cached one.
struct Products<'a> {
    values: &'a [IntegerPolynomial],
    memo: HashMap<Vec<u32>, IntegerPolynomial>,
    run: &'a Run,
}

impl Products<'_> {
    fn of(&mut self, exponents: &[u32]) -> Result<IntegerPolynomial, PolynomialError> {
        let mut key = exponents.to_vec();
        let mut missing = Vec::new();
        let mut product = loop {
            let Some(i) = key.iter().position(|&e| e > 0) else {
                break IntegerPolynomial::constant(Integer::ONE);
            };
            if let Some(found) = self.memo.get(&key) {
                break found.clone();
            }
            missing.push((key.clone(), i));
            key[i] -= 1;
        };
        for (key, i) in missing.into_iter().rev() {
            product = product.multiply(&self.values[i], self.run)?;
            self.memo.insert(key, product.clone());
        }
        Ok(product)
    }
}

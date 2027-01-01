//! Classical polynomial systems, from their definitions.

use verin_polynomials::{Monomial, MonomialOrder, MultivariateIntegerPolynomial};

use crate::support::integer;

type Terms = Vec<(Vec<u32>, i64)>;

fn system(
    order: MonomialOrder,
    count: usize,
    polynomials: Vec<Terms>,
) -> Vec<MultivariateIntegerPolynomial> {
    polynomials
        .into_iter()
        .map(|terms| {
            let terms = terms
                .into_iter()
                .map(|(exponents, c)| (Monomial::new(exponents), integer(c)))
                .collect();
            // Equal monomials are added up.
            MultivariateIntegerPolynomial::new(count, order, terms).unwrap()
        })
        .collect()
}

/// The product of some of `count` variables.
fn product(count: usize, variables: &[usize]) -> Vec<u32> {
    let mut exponents = vec![0; count];
    for &variable in variables {
        exponents[variable] += 1;
    }
    exponents
}

/// `u_m = Σ u_i u_(m-i)` for `m < n`, with `u_i = u_(-i)` and zero beyond
/// `n`, and `Σ u_i = 1`, in `n + 1` variables.
pub fn katsura(n: usize, order: MonomialOrder) -> Vec<MultivariateIntegerPolynomial> {
    let count = n + 1;
    let limit = n as i64;
    let mut polynomials: Vec<Terms> = (0..n)
        .map(|m| {
            let mut terms = vec![(product(count, &[m]), -1)];
            for i in -limit..=limit {
                let other = (m as i64 - i).unsigned_abs() as usize;
                if other <= n {
                    terms.push((product(count, &[i.unsigned_abs() as usize, other]), 1));
                }
            }
            terms
        })
        .collect();
    let mut last = vec![(vec![0; count], -1), (product(count, &[0]), 1)];
    last.extend((1..=n).map(|i| (product(count, &[i]), 2)));
    polynomials.push(last);
    system(order, count, polynomials)
}

/// The sums of the products of `k` neighbors on a circle of `n` variables,
/// `k < n`, and the product of all less 1.
pub fn cyclic(n: usize, order: MonomialOrder) -> Vec<MultivariateIntegerPolynomial> {
    let mut polynomials: Vec<Terms> = (1..n)
        .map(|k| {
            (0..n)
                .map(|start| {
                    let factors: Vec<usize> = (start..start + k).map(|j| j % n).collect();
                    (product(n, &factors), 1)
                })
                .collect()
        })
        .collect();
    polynomials.push(vec![(vec![1; n], 1), (vec![0; n], -1)]);
    system(order, n, polynomials)
}

/// `(x_k + Σ x_i x_(i+k)) x_n = k` and `Σ x_i = -1`, the sums over variables
/// before `x_n`.
pub fn eco(n: usize, order: MonomialOrder) -> Vec<MultivariateIntegerPolynomial> {
    let mut polynomials: Vec<Terms> = (1..n)
        .map(|k| {
            let mut terms = vec![(vec![0; n], -(k as i64)), (product(n, &[k - 1, n - 1]), 1)];
            terms.extend((1..n - k).map(|i| (product(n, &[i - 1, i + k - 1, n - 1]), 1)));
            terms
        })
        .collect();
    let mut last = vec![(vec![0; n], 1)];
    last.extend((0..n - 1).map(|i| (product(n, &[i]), 1)));
    polynomials.push(last);
    system(order, n, polynomials)
}

/// `10 x_i Σ x_j^2 - 11 x_i + 10`, the sum over `j ≠ i`.
pub fn noon(n: usize, order: MonomialOrder) -> Vec<MultivariateIntegerPolynomial> {
    let polynomials = (0..n)
        .map(|i| {
            let mut terms = vec![(vec![0; n], 10), (product(n, &[i]), -11)];
            for j in (0..n).filter(|&j| j != i) {
                terms.push((product(n, &[i, j, j]), 10));
            }
            terms
        })
        .collect();
    system(order, n, polynomials)
}

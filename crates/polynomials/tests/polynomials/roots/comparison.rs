//! Two polynomials may share a root: comparing it with itself is decided,
//! not refined without end.

use std::cmp::Ordering;

use verin_polynomials::{IntegerPolynomial, RootLocation, compare_roots};

use crate::support::{polynomial, run};

/// Every root of `p`, in root order.
fn locations(p: &IntegerPolynomial) -> Vec<RootLocation> {
    let isolation = p.isolate_roots(&run()).unwrap();
    let real = isolation.real.into_iter().map(RootLocation::Real);
    real.chain(isolation.complex.into_iter().map(RootLocation::Complex))
        .collect()
}

/// The order of the root `i` of `p` and the root `j` of `q`, both ways.
fn compare_isolated(
    (p, of_p, i): (&IntegerPolynomial, &[RootLocation], usize),
    (q, of_q, j): (&IntegerPolynomial, &[RootLocation], usize),
) -> Ordering {
    let (mut a, mut b) = (of_p[i].clone(), of_q[j].clone());
    let forward = compare_roots(p, &mut a, q, &mut b, &run()).unwrap();
    let (mut a, mut b) = (of_p[i].clone(), of_q[j].clone());
    let backward = compare_roots(q, &mut b, p, &mut a, &run()).unwrap();
    assert_eq!(forward, backward.reverse());
    forward
}

fn compare(p: &IntegerPolynomial, i: usize, q: &IntegerPolynomial, j: usize) -> Ordering {
    compare_isolated((p, &locations(p), i), (q, &locations(q), j))
}

/// Compares the roots `i` of `p` with all of `q`, where `i` is the root
/// `shared` of `q`.
fn shares(p: &IntegerPolynomial, q: &IntegerPolynomial, roots: &[(usize, usize)]) {
    let (of_p, of_q) = (locations(p), locations(q));
    for &(i, shared) in roots {
        for j in 0..of_q.len() {
            let order = compare_isolated((p, &of_p, i), (q, &of_q, j));
            assert_eq!(order, shared.cmp(&j));
        }
    }
}

#[test]
fn a_shared_real_root_is_equal() {
    let _guard = verin_test_support::start();
    // x^2 - 2, and (x^2 - 2)(x^2 - 3) with the roots -√3, -√2, √2, √3.
    let p = polynomial(&[-2, 0, 1]);
    let q = polynomial(&[6, 0, -5, 0, 1]);
    shares(&p, &q, &[(0, 1), (1, 2)]);
}

#[test]
fn a_shared_rational_root_is_equal() {
    let _guard = verin_test_support::start();
    // The root 1 of x - 1 and of (x - 1)(x^2 - 2).
    let linear = polynomial(&[-1, 1]);
    let product = polynomial(&[2, -2, -1, 1]);
    shares(&linear, &product, &[(0, 1)]);
}

#[test]
fn close_real_roots_are_different() {
    let _guard = verin_test_support::start();
    // 665857/470832 is above √2 by less than 2^-38.
    let p = polynomial(&[-2, 0, 1]);
    let q = polynomial(&[-665_857, 470_832]);
    assert_eq!(compare(&p, 1, &q, 0), Ordering::Less);
}

#[test]
fn a_shared_complex_root_is_equal() {
    let _guard = verin_test_support::start();
    // x^2 + 1, and (x^2 + 1)(x - 1), whose last two roots are -i and i.
    let p = polynomial(&[1, 0, 1]);
    let q = polynomial(&[-1, 1, -1, 1]);
    shares(&p, &q, &[(0, 1), (1, 2)]);
}

#[test]
fn another_root_with_an_equal_real_part_is_different() {
    let _guard = verin_test_support::start();
    let p = polynomial(&[2, 0, 1]);
    let other = polynomial(&[3, 0, 1]);
    assert_eq!(compare(&p, 1, &other, 1), Ordering::Less);
}

#[test]
#[ignore = "slow: isolates two pairs of complex roots"]
fn a_shared_complex_root_among_two_pairs_is_equal() {
    let _guard = verin_test_support::start();
    // x^2 + 2, and (x^2 + 2)(x^2 + x + 1), whose last two roots are -i√2
    // and i√2.
    let p = polynomial(&[2, 0, 1]);
    let q = polynomial(&[2, 2, 3, 1, 1]);
    shares(&p, &q, &[(0, 2), (1, 3)]);
}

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

fn compare(p: &IntegerPolynomial, i: usize, q: &IntegerPolynomial, j: usize) -> Ordering {
    let (mut a, mut b) = (locations(p).remove(i), locations(q).remove(j));
    let forward = compare_roots(p, &mut a, q, &mut b, &run()).unwrap();
    let (mut a, mut b) = (locations(p).remove(i), locations(q).remove(j));
    let backward = compare_roots(q, &mut b, p, &mut a, &run()).unwrap();
    assert_eq!(forward, backward.reverse());
    forward
}

#[test]
fn a_shared_real_root_is_equal() {
    let _guard = verin_test_support::start();
    // x^2 - 2, and (x^2 - 2)(x^2 - 3) with the roots -√3, -√2, √2, √3.
    let p = polynomial(&[-2, 0, 1]);
    let q = polynomial(&[6, 0, -5, 0, 1]);
    for (i, shared) in [(0, 1), (1, 2)] {
        for j in 0..4 {
            assert_eq!(compare(&p, i, &q, j), shared.cmp(&j));
        }
    }
    // The rational root 1 of x - 1 and of (x - 1)(x^2 - 2).
    let linear = polynomial(&[-1, 1]);
    let product = polynomial(&[2, -2, -1, 1]);
    for j in 0..3 {
        assert_eq!(compare(&linear, 0, &product, j), 1.cmp(&j));
    }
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
    // x^2 + 2, and (x^2 + 2)(x^2 + x + 1), whose last two roots are -i√2
    // and i√2.
    let p = polynomial(&[2, 0, 1]);
    let q = polynomial(&[2, 2, 3, 1, 1]);
    for (i, shared) in [(0, 2), (1, 3)] {
        for j in 0..4 {
            assert_eq!(compare(&p, i, &q, j), shared.cmp(&j));
        }
    }
    // Equal real parts, but another root.
    let other = polynomial(&[3, 0, 1]);
    assert_eq!(compare(&p, 1, &other, 1), Ordering::Less);
}

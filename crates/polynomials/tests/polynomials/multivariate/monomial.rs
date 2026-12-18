//! Monomials and monomial orders.

use std::cmp::Ordering;

use verin_polynomials::{Monomial, MonomialOrder, PolynomialError};

use crate::support::{CASES, Generator};

const LEX: MonomialOrder = MonomialOrder::Lexicographic;
const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

fn m(exponents: &[u32]) -> Monomial {
    Monomial::new(exponents.to_vec())
}

/// Examples from Cox, Little, and O'Shea, section 2.2.
#[test]
fn known_comparisons() {
    let _test = verin_test_support::start();
    assert_eq!(
        m(&[1, 2, 0]).compare(&m(&[0, 3, 4]), LEX),
        Ordering::Greater
    );
    assert_eq!(
        m(&[3, 2, 4]).compare(&m(&[3, 2, 1]), LEX),
        Ordering::Greater
    );
    assert_eq!(
        m(&[4, 7, 1]).compare(&m(&[4, 2, 3]), GREVLEX),
        Ordering::Greater
    );
    assert_eq!(
        m(&[1, 5, 2]).compare(&m(&[4, 1, 3]), GREVLEX),
        Ordering::Greater
    );
    // Lex prefers x even at lower total degree; grevlex does not.
    assert_eq!(
        m(&[1, 0, 0]).compare(&m(&[0, 5, 0]), LEX),
        Ordering::Greater
    );
    assert_eq!(
        m(&[1, 0, 0]).compare(&m(&[0, 5, 0]), GREVLEX),
        Ordering::Less
    );
    assert_eq!(
        m(&[1, 2, 3]).compare(&m(&[1, 2, 3]), GREVLEX),
        Ordering::Equal
    );
}

/// Total, transitive, and compatible with multiplication; 1 is least.
#[test]
fn orders_are_monomial_orders() {
    let _test = verin_test_support::start();
    let mut generator = Generator::new(400);
    for _ in 0..CASES * 4 {
        let order = generator.order();
        let a = generator.monomial(3, 4);
        let b = generator.monomial(3, 4);
        let c = generator.monomial(3, 4);
        assert_eq!(a.compare(&b, order), b.compare(&a, order).reverse());
        assert_eq!(a.compare(&b, order) == Ordering::Equal, a == b);
        if a.compare(&b, order) != Ordering::Less && b.compare(&c, order) != Ordering::Less {
            assert_ne!(a.compare(&c, order), Ordering::Less);
        }
        let ac = a.multiply(&c).unwrap();
        let bc = b.multiply(&c).unwrap();
        assert_eq!(ac.compare(&bc, order), a.compare(&b, order));
        assert_ne!(a.compare(&Monomial::one(3), order), Ordering::Less);
    }
}

#[test]
fn division_and_degrees() {
    let _test = verin_test_support::start();
    let a = m(&[2, 1, 0]);
    let b = m(&[1, 1, 0]);
    assert!(b.divides(&a));
    assert!(!a.divides(&b));
    assert_eq!(a.divide(&b), Some(m(&[1, 0, 0])));
    assert_eq!(b.divide(&a), None);
    assert_eq!(a.total_degree(), 3);
    assert_eq!(a.variable_count(), 3);
    assert_eq!(Monomial::variable(3, 1), Some(m(&[0, 1, 0])));
    assert_eq!(Monomial::variable(3, 3), None);
    assert_eq!(
        m(&[u32::MAX]).multiply(&m(&[1])),
        Err(PolynomialError::ExponentOverflow)
    );
    assert_eq!(
        m(&[1]).multiply(&m(&[1, 0])),
        Err(PolynomialError::DifferentRings)
    );
    assert!(!m(&[1]).divides(&m(&[1, 0])));
}

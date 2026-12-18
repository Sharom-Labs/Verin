//! Pratt primality certificates.

use verin_number_theory::{PrattCertificate, is_prime_u64};

use crate::support::{CASES, Generator, run};

#[test]
fn certificates_exist_exactly_for_primes() {
    let _test = verin_test_support::start();
    let run = run();
    for n in 0..200 {
        let certificate = PrattCertificate::new(n, &run).unwrap();
        assert_eq!(certificate.is_some(), is_prime_u64(n), "{n}");
        if let Some(certificate) = certificate {
            assert_eq!(certificate.prime(), n);
            assert!(certificate.check(), "{n}");
        }
    }
}

#[test]
fn large_primes_certify() {
    let _test = verin_test_support::start();
    let run = run();
    for prime in [18_446_744_073_709_551_557, (1 << 61) - 1, 1_000_003] {
        let certificate = PrattCertificate::new(prime, &run).unwrap().unwrap();
        assert!(certificate.check());
        let mut product = 1u64;
        for factor in certificate.factors() {
            assert!(factor.check());
            product = product.saturating_mul(factor.prime());
        }
        assert_eq!((prime - 1) % product, 0);
    }
}

#[test]
fn random_primes_certify() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(80);
    let mut found = 0;
    while found < CASES / 4 {
        let n = generator.next_u64() >> 20;
        if is_prime_u64(n) {
            assert!(PrattCertificate::new(n, &run).unwrap().unwrap().check());
            found += 1;
        }
    }
}

#[test]
fn check_rejects_wrong_certificates() {
    let _test = verin_test_support::start();
    let two = PrattCertificate::from_parts(2, 1, vec![]);
    let three = PrattCertificate::from_parts(3, 2, vec![two.clone()]);
    assert!(two.check() && three.check());
    // 7 - 1 = 2 * 3; 3 is a primitive root modulo 7, 2 is not (order 3).
    let seven = PrattCertificate::from_parts(7, 3, vec![two.clone(), three.clone()]);
    assert!(seven.check());
    assert!(!PrattCertificate::from_parts(7, 2, vec![two.clone(), three.clone()]).check());
    // Missing the factor 3 of 6.
    assert!(!PrattCertificate::from_parts(7, 3, vec![two.clone()]).check());
    // 9 - 1 = 2^3, but no witness makes 9 look prime.
    for witness in 0..9 {
        assert!(!PrattCertificate::from_parts(9, witness, vec![two.clone()]).check());
    }
    // A wrong sub-certificate.
    let bad_three = PrattCertificate::from_parts(3, 1, vec![two.clone()]);
    assert!(!PrattCertificate::from_parts(7, 3, vec![two, bad_three]).check());
    assert!(!PrattCertificate::from_parts(1, 1, vec![]).check());
}

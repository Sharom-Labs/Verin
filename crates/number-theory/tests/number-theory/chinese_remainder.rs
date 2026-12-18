//! The Chinese remainder theorem.

use verin_arithmetic::Integer;
use verin_number_theory::{NumberTheoryError, chinese_remainder};

use crate::support::{CASES, Generator, integer, run};

fn floor_mod(value: &Integer, modulus: &Integer) -> Integer {
    value.divide_floor(modulus, &run()).unwrap().1
}

#[test]
fn known_systems() {
    let _test = verin_test_support::start();
    let run = run();
    let result = chinese_remainder(
        &[integer(2), integer(3), integer(2)],
        &[integer(3), integer(5), integer(7)],
        &run,
    );
    assert_eq!(result.unwrap(), Some((integer(23), integer(105))));
    // Shared factor 2, consistent.
    let result = chinese_remainder(&[integer(1), integer(3)], &[integer(4), integer(6)], &run);
    assert_eq!(result.unwrap(), Some((integer(9), integer(12))));
    // Shared factor 2, inconsistent.
    let result = chinese_remainder(&[integer(1), integer(2)], &[integer(4), integer(6)], &run);
    assert_eq!(result.unwrap(), None);
    assert_eq!(
        chinese_remainder(&[], &[], &run).unwrap(),
        Some((Integer::ZERO, Integer::ONE))
    );
    assert_eq!(
        chinese_remainder(&[integer(1)], &[integer(0)], &run),
        Err(NumberTheoryError::NonPositiveModulus)
    );
    assert_eq!(
        chinese_remainder(&[integer(1)], &[], &run),
        Err(NumberTheoryError::LengthMismatch)
    );
}

/// The solution satisfies every congruence and lies in 0..lcm.
#[test]
fn solutions_satisfy_every_congruence() {
    let _test = verin_test_support::start();
    let run = run();
    let mut generator = Generator::new(60);
    for _ in 0..CASES {
        let count = 1 + generator.below(4) as usize;
        let secret = generator.integer(2);
        let mut residues = Vec::new();
        let mut moduli = Vec::new();
        for _ in 0..count {
            let modulus = generator.integer(1).abs().add(&Integer::ONE);
            residues.push(
                floor_mod(&secret, &modulus).add(
                    &modulus
                        .multiply(&integer(generator.below(3) as i128 - 1), &run)
                        .unwrap(),
                ),
            );
            moduli.push(modulus);
        }
        let (value, lcm) = chinese_remainder(&residues, &moduli, &run)
            .unwrap()
            .unwrap();
        assert!(value.signum() >= 0 && value < lcm);
        assert_eq!(value, floor_mod(&secret, &lcm));
        for (residue, modulus) in residues.iter().zip(&moduli) {
            assert_eq!(floor_mod(&value, modulus), floor_mod(residue, modulus));
        }
    }
}

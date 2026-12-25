//! Test Eisenstein without expanding a translated polynomial. Over F_p,
//! f(x+r) is a monomial iff f(x) = lc(f) (x-r)^n. The constant of
//! f(x+r) is checked by Horner evaluation modulo p².

use verin_arithmetic::Integer;
use verin_execution::Run;
use verin_number_theory::{Modulus, remainder_u64};

use super::IrreducibilityEvidence;
use crate::{IntegerPolynomial, PolynomialError};

const PRIMES: [u64; 11] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31];

pub(super) fn certify(
    input: &IntegerPolynomial,
    run: &Run,
) -> Result<Option<IrreducibilityEvidence>, PolynomialError> {
    let c = input.coefficients();
    if c.len() <= 2 || c[0].is_zero() {
        return Ok(None);
    }
    for reversed in [false, true] {
        for prime in PRIMES {
            run.check()?;
            if let Some(shift) = witness(c, reversed, prime, run)? {
                return Ok(Some(IrreducibilityEvidence::Eisenstein {
                    prime,
                    shift,
                    reversed,
                }));
            }
        }
    }
    Ok(None)
}

fn witness(
    c: &[Integer],
    reversed: bool,
    prime: u64,
    run: &Run,
) -> Result<Option<u64>, PolynomialError> {
    let n = c.len() - 1;
    let at = |i| &c[if reversed { n - i } else { i }];
    let field = Modulus::new(prime).expect("prime modulus");
    let leading = remainder_u64(at(n), prime);
    if leading == 0 {
        return Ok(None);
    }
    // Lucas: the coefficient at n - p^v_p(n) is −r times the
    // first nonzero base-p digit of n (and the leading coefficient).
    let mut digit = n as u64;
    let mut stride = 1;
    while digit.is_multiple_of(prime) {
        digit /= prime;
        stride *= prime;
    }
    let scale = field.multiply(leading, digit % prime);
    let minus_shift = field.multiply(
        remainder_u64(at(n - stride as usize), prime),
        field.inverse(scale).expect("nonzero"),
    );
    let shift = field.subtract(0, minus_shift);
    if shift == 0 {
        if remainder_u64(at(0), prime * prime) == 0 {
            return Ok(None);
        }
        for i in 0..n {
            run.check()?;
            if remainder_u64(at(i), prime) != 0 {
                return Ok(None);
            }
        }
        return Ok(Some(0));
    }
    let square = Modulus::new(prime * prime).expect("positive modulus");
    let mut value = 0;
    for i in (0..=n).rev() {
        run.check()?;
        value = square.add(
            square.multiply(value, shift),
            remainder_u64(at(i), prime * prime),
        );
    }
    if value == 0 || !value.is_multiple_of(prime) {
        return Ok(None);
    }
    let mut factorial = [1; 31];
    let mut inverse_factorial = [1; 31];
    for i in 1..prime as usize {
        factorial[i] = field.multiply(factorial[i - 1], i as u64);
        inverse_factorial[i] = field.inverse(factorial[i]).expect("nonzero factorial");
    }
    let mut power = leading;
    for i in (0..n).rev() {
        run.check()?;
        power = field.multiply(power, minus_shift);
        let (mut top, mut bottom) = (n as u64, i as u64);
        let mut expected = power;
        while bottom != 0 {
            let (a, b) = ((top % prime) as usize, (bottom % prime) as usize);
            if a < b {
                expected = 0;
                break;
            }
            let choose = field.multiply(
                factorial[a],
                field.multiply(inverse_factorial[b], inverse_factorial[a - b]),
            );
            expected = field.multiply(expected, choose);
            top /= prime;
            bottom /= prime;
        }
        if remainder_u64(at(i), prime) != expected {
            return Ok(None);
        }
    }
    Ok(Some(shift))
}

//! Pollard's rho method with Brent's cycle detection (Brent 1980).

use cedar_execution::{Interrupt, Run};

use crate::extended_gcd::gcd_u64;
use crate::modular::Montgomery;

/// Steps whose differences are multiplied together before one gcd.
const BATCH: u64 = 128;

/// A nontrivial factor of an odd composite `n` above 100^2 with no factor
/// below 100. Tries the maps `x ↦ x^2 + c` for c = 1, 2, ... until one
/// splits `n`.
pub(super) fn find_factor(n: u64, run: &Run) -> Result<u64, Interrupt> {
    let montgomery = Montgomery::new(n);
    let mut increment: u64 = 1;
    loop {
        let constant = montgomery.encode(increment);
        if let Some(factor) = brent(n, &montgomery, constant, run)? {
            return Ok(factor);
        }
        increment += 1;
    }
}

/// One run of Brent's algorithm; `None` when it found only `n` itself.
fn brent(
    n: u64,
    montgomery: &Montgomery,
    constant: u64,
    run: &Run,
) -> Result<Option<u64>, Interrupt> {
    let step = |value: u64| montgomery.add(montgomery.multiply(value, value), constant);
    let mut y = montgomery.encode(2);
    let mut x = y;
    let mut saved = y;
    let mut product = montgomery.one();
    let mut gcd = 1;
    let mut length: u64 = 1;
    while gcd == 1 {
        run.check()?;
        x = y;
        let mut index = 0;
        while index < length {
            y = step(y);
            index += 1;
        }
        let mut done = 0;
        while done < length && gcd == 1 {
            saved = y;
            let count = if BATCH < length - done {
                BATCH
            } else {
                length - done
            };
            let mut index = 0;
            while index < count {
                y = step(y);
                product = montgomery.multiply(product, difference(x, y));
                index += 1;
            }
            // gcd(a R, n) = gcd(a, n) because R = 2^64 is coprime to odd n.
            gcd = gcd_u64(product, n);
            done += count;
        }
        length *= 2;
    }
    if gcd == n {
        // The batch overshot: redo its steps one gcd at a time.
        loop {
            saved = step(saved);
            gcd = gcd_u64(difference(x, saved), n);
            if gcd != 1 {
                break;
            }
        }
    }
    if gcd == n { Ok(None) } else { Ok(Some(gcd)) }
}

fn difference(left: u64, right: u64) -> u64 {
    left.abs_diff(right)
}

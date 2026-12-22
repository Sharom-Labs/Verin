//! Bézout cofactors for the small primes used by Hensel lifting.

use verin_execution::Run;

use crate::{ModularPolynomial, PolynomialError};

type Pair = (ModularPolynomial, ModularPolynomial);

pub(super) fn cofactors(
    left: &ModularPolynomial,
    right: &ModularPolynomial,
    run: &Run,
) -> Result<Pair, PolynomialError> {
    macro_rules! dispatch {
        ($($p:literal),+) => { match left.modulus().value() {
            $($p => small::<$p>(left, right, run),)+
            _ => left.extended_gcd(right, run).map(|(_, s, t)| (s, t)),
        } };
    }
    dispatch!(
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61
    )
}

// Preserve the two Bézout identities during Euclid. Each quotient digit
// updates the remainder and both source rows at the same offset. The old
// extended GCD multiplies two polynomials by the quotient in separate
// passes; here the consecutive scaled additions share their reduction.
fn small<const P: u32>(
    left: &ModularPolynomial,
    right: &ModularPolynomial,
    run: &Run,
) -> Result<Pair, PolynomialError> {
    let field = left.modulus();
    let read = |input: &ModularPolynomial| input.coefficients().iter().map(|&x| x as u32).collect();
    let [mut a, mut s, mut t] = [read(left), vec![1], Vec::new()];
    let [mut b, mut u, mut v] = [read(right), Vec::new(), vec![1]];
    let mut inverses = [0; 61];
    for i in 1..P {
        inverses[i as usize] = field.inverse(u64::from(i)).expect("prime field") as u32;
    }
    while let Some(&leading) = b.last() {
        run.check()?;
        let inverse = inverses[leading as usize];
        if a.len() >= b.len() {
            let shift = a.len() - b.len();
            if !u.is_empty() {
                s.resize(s.len().max(u.len() + shift), 0);
            }
            if !v.is_empty() {
                t.resize(t.len().max(v.len() + shift), 0);
            }
            while a.len() >= b.len() {
                run.check()?;
                let x = a.pop().expect("nonempty remainder") % P;
                if x == 0 {
                    continue;
                }
                let shift = a.len() + 1 - b.len();
                let factor = P - x * inverse % P;
                add_scaled(&mut a[shift..], &b[..b.len() - 1], factor);
                if !u.is_empty() {
                    add_scaled(&mut s[shift..], &u, factor);
                }
                if !v.is_empty() {
                    add_scaled(&mut t[shift..], &v, factor);
                }
            }
            for row in [&mut a, &mut s, &mut t] {
                for x in row.iter_mut() {
                    *x %= P;
                }
                row.truncate(row.iter().rposition(|&x| x != 0).map_or(0, |i| i + 1));
            }
        }
        std::mem::swap(&mut a, &mut b);
        std::mem::swap(&mut s, &mut u);
        std::mem::swap(&mut t, &mut v);
    }
    let [g] = a.as_slice() else {
        return Err(PolynomialError::NotInvertible);
    };
    let normalize = |row: Vec<_>| {
        let inv = inverses[*g as usize];
        ModularPolynomial::new(
            field,
            row.into_iter().map(|x| u64::from(x * inv % P)).collect(),
        )
    };
    Ok((normalize(s), normalize(t)))
}

// At most 4096 digits contribute per lane, and every product is < 61².
fn add_scaled(to: &mut [u32], from: &[u32], factor: u32) {
    for (x, &y) in to.iter_mut().zip(from) {
        *x += factor * y;
    }
}

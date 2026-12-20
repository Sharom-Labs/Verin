//! A bounded irreducibility shortcut for quadratic composition.

use verin_execution::Run;
use verin_number_theory::{Modulus, is_prime_u64, remainder_u64};

use super::{IrreducibilityEvidence, recombine};
use crate::{IntegerPolynomial, PolynomialError};

pub(super) fn certify(
    input: &IntegerPolynomial,
    run: &Run,
) -> Result<Option<IrreducibilityEvidence>, PolynomialError> {
    let coefficients = input.coefficients();
    if coefficients.len().is_multiple_of(2)
        || coefficients.iter().skip(1).step_by(2).any(|c| !c.is_zero())
    {
        return Ok(None);
    }
    let base = IntegerPolynomial::new(coefficients.iter().step_by(2).cloned().collect());
    let Some((prime, root)) = nonsquare_root(&base, run)? else {
        return Ok(None);
    };
    let Some(base) = recombine::certify(&base, run)? else {
        return Ok(None);
    };
    // The simple root lifts to a p-adic root α of g. Its nonzero
    // nonsquare residue implies α is not a square in Q_p, hence not in
    // Q(α). Adjoining √α doubles the degree of the irreducible g.
    Ok(Some(IrreducibilityEvidence::QuadraticComposition {
        prime,
        root,
        base: Box::new(base),
    }))
}

fn nonsquare_root(
    base: &IntegerPolynomial,
    run: &Run,
) -> Result<Option<(u64, u64)>, PolynomialError> {
    for prime in (3..=257).step_by(2).filter(|&p| is_prime_u64(p)) {
        run.check()?;
        let field = Modulus::new(prime).expect("prime modulus");
        let residues: Vec<_> = base
            .coefficients()
            .iter()
            .map(|c| remainder_u64(c, prime))
            .collect();
        let mut squares = [false; 257];
        for r in 1..=prime / 2 {
            squares[field.multiply(r, r) as usize] = true;
        }
        for r in 1..prime {
            run.check()?;
            if squares[r as usize] {
                continue;
            }
            let value = residues
                .iter()
                .rev()
                .fold(0, |value, &c| field.add(field.multiply(r, value), c));
            if value != 0 {
                continue;
            }
            let derivative = residues
                .iter()
                .enumerate()
                .skip(1)
                .rev()
                .fold(0, |d, (i, &c)| {
                    field.add(
                        field.multiply(r, d),
                        field.multiply(field.reduce(i as u64), c),
                    )
                });
            if derivative != 0 {
                return Ok(Some((prime, r)));
            }
        }
    }
    Ok(None)
}

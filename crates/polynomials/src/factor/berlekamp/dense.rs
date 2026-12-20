//! Berlekamp elimination over small primes. Keep each pivot and its
//! preimage in compact rows, and use a compile-time modulus so scaled
//! row additions can vectorize without variable division.

use verin_execution::Run;

use crate::{ModularPolynomial, PolynomialError};

type Row = Vec<u16>;
type Basis = Vec<ModularPolynomial>;

pub(super) fn try_basis(
    polynomial: &ModularPolynomial,
    run: &Run,
) -> Result<Option<Basis>, PolynomialError> {
    if polynomial.coefficients().len() < 24 {
        return Ok(None);
    }
    macro_rules! dispatch {
        ($($p:literal),+) => {
            match polynomial.modulus().value() {
                $($p => basis::<$p>(polynomial, run).map(Some),)+
                _ => Ok(None),
            }
        };
    }
    dispatch!(
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61
    )
}

fn basis<const P: u16>(
    polynomial: &ModularPolynomial,
    run: &Run,
) -> Result<Basis, PolynomialError> {
    let f = polynomial.coefficients();
    let n = f.len() - 1;
    let field = polynomial.modulus();
    let mut image = vec![0; n];
    image[0] = 1;
    let coeff = f[..n].iter().map(|&c| c as u16).collect::<Vec<_>>();
    let mut pivots: Vec<Option<(Row, Row)>> = vec![None; n];
    let mut kernel = vec![ModularPolynomial::constant(field, 1)];
    for power in 1..n {
        run.check()?;
        // Advance x^(p*(i-1)) to x^(p*i), reducing one degree at a time.
        for _ in 0..P {
            let top = image[n - 1];
            image.copy_within(..n - 1, 1);
            image[0] = 0;
            if top != 0 {
                accumulate::<P>(&mut image, &coeff, P - top);
            }
        }
        let mut column = image.clone();
        column[power] = (column[power] + P - 1) % P;
        let mut source = vec![0; power + 1];
        source[power] = 1;
        for row in (0..n).rev() {
            let leading = column[row];
            if leading == 0 {
                continue;
            }
            if let Some((pivot, preimage)) = &pivots[row] {
                run.check()?;
                // The top entry vanishes exactly. Later tests only read
                // lower entries, so do not write it or previously cleared rows.
                accumulate::<P>(&mut column[..row], pivot, P - leading);
                accumulate::<P>(&mut source, preimage, P - leading);
            } else {
                let inverse = field
                    .inverse(leading as u64)
                    .ok_or(PolynomialError::NotInvertible)? as u16;
                column.truncate(row);
                scale::<P>(&mut column, inverse);
                scale::<P>(&mut source, inverse);
                pivots[row] = Some((std::mem::take(&mut column), std::mem::take(&mut source)));
                break;
            }
        }
        if !source.is_empty() {
            kernel.push(ModularPolynomial::new(
                field,
                source.into_iter().map(u64::from).collect(),
            ));
        }
    }
    Ok(kernel)
}

#[inline(never)]
fn accumulate<const P: u16>(output: &mut [u16], row: &[u16], factor: u16) {
    for (x, &y) in output.iter_mut().zip(row) {
        *x = (*x + factor * y) % P;
    }
}

fn scale<const P: u16>(row: &mut [u16], factor: u16) {
    if factor != 1 {
        for x in row {
            *x = (*x * factor) % P;
        }
    }
}

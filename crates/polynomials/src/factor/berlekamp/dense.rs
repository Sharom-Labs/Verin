//! Berlekamp elimination over small primes. Use compact pivot rows and
//! defer the preimage calculation until a column actually vanishes. A
//! compile-time modulus enables vectorized scaled row additions.

use verin_execution::Run;

use crate::{ModularPolynomial, PolynomialError};

struct Pivot {
    row: Vec<u16>,
    eliminated_by: Vec<u16>,
    inverse: u16,
}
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
    let mut row_to_power = vec![0; n];
    let mut pivots: Vec<Option<Pivot>> = (0..n).map(|_| None).collect();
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
        let mut used = vec![0; power];
        let mut independent = false;
        for row in (0..n).rev() {
            let leading = column[row];
            if leading == 0 {
                continue;
            }
            let pivot_power = row_to_power[row];
            if pivot_power != 0 {
                run.check()?;
                let pivot = pivots[pivot_power].as_ref().expect("recorded pivot");
                accumulate::<P>(&mut column[..row], &pivot.row, P - leading);
                used[pivot_power] = leading;
            } else {
                let inverse = field
                    .inverse(leading as u64)
                    .ok_or(PolynomialError::NotInvertible)? as u16;
                column.truncate(row);
                scale::<P>(&mut column, inverse);
                row_to_power[row] = power;
                pivots[power] = Some(Pivot {
                    row: column,
                    eliminated_by: std::mem::take(&mut used),
                    inverse,
                });
                independent = true;
                break;
            }
        }
        if !independent {
            // image(power) = sum(used[j] * pivot[j]). Substitute each
            // pivot in reverse construction order, yielding the preimage
            // in the original monomial basis.
            let mut source = vec![0; power + 1];
            source[power] = 1;
            for j in (1..power).rev() {
                let coefficient = used[j];
                if coefficient != 0 {
                    run.check()?;
                    let pivot = pivots[j].as_ref().expect("recorded pivot");
                    let coefficient = (coefficient * pivot.inverse) % P;
                    source[j] = u64::from(P - coefficient);
                    accumulate::<P>(&mut used[..j], &pivot.eliminated_by, P - coefficient);
                }
            }
            kernel.push(ModularPolynomial::new(field, source));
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

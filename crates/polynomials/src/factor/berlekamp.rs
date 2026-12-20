//! Berlekamp's algorithm for a monic square-free polynomial over a small
//! prime field. The fixed subalgebra of Frobenius is one copy of the prime
//! field per irreducible factor. No random choices, even in characteristic 2.

mod dense;

use crate::{ModularPolynomial, PolynomialError};
use verin_execution::Run;

fn product_modulo(
    left: &ModularPolynomial,
    right: &ModularPolynomial,
    polynomial: &ModularPolynomial,
    run: &Run,
) -> Result<ModularPolynomial, PolynomialError> {
    Ok(left
        .multiply(right, run)?
        .divide_with_remainder(polynomial, run)?
        .1)
}

fn frobenius(
    polynomial: &ModularPolynomial,
    run: &Run,
) -> Result<ModularPolynomial, PolynomialError> {
    let field = polynomial.modulus();
    let mut power = ModularPolynomial::variable(field);
    let mut result = ModularPolynomial::constant(field, 1);
    let mut exponent = field.value();
    while exponent > 0 {
        run.check()?;
        if exponent % 2 == 1 {
            result = product_modulo(&result, &power, polynomial, run)?;
        }
        exponent /= 2;
        if exponent > 0 {
            power = product_modulo(&power, &power, polynomial, run)?;
        }
    }
    Ok(result)
}

/// Column elimination on Frobenius minus identity. Carry the preimage
/// through the same operations; a vanishing column gives a kernel vector.
fn basis(
    polynomial: &ModularPolynomial,
    run: &Run,
) -> Result<Vec<ModularPolynomial>, PolynomialError> {
    let field = polynomial.modulus();
    let degree = polynomial.degree().unwrap_or(0);
    let step = frobenius(polynomial, run)?;
    let one = ModularPolynomial::constant(field, 1);
    let mut image = one.clone();
    let mut fixed = vec![one.clone()];
    let mut pivots: Vec<Option<(ModularPolynomial, ModularPolynomial)>> = vec![None; degree];
    for index in 1..degree {
        run.check()?;
        image = product_modulo(&image, &step, polynomial, run)?;
        let mut preimage = one.shift(index);
        let mut column = image.subtract(&preimage)?;
        loop {
            run.check()?;
            let Some(row) = column.degree() else {
                fixed.push(preimage);
                break;
            };
            let leading = column.leading_coefficient();
            if let Some((pivot, source)) = &pivots[row] {
                column = column.subtract(&pivot.scale(leading))?;
                preimage = preimage.subtract(&source.scale(leading))?;
            } else {
                let inverse = field
                    .inverse(leading)
                    .ok_or(PolynomialError::NotInvertible)?;
                pivots[row] = Some((column.scale(inverse), preimage.scale(inverse)));
                break;
            }
        }
    }
    Ok(fixed)
}

pub(super) fn split(
    polynomial: ModularPolynomial,
    run: &Run,
) -> Result<Vec<ModularPolynomial>, PolynomialError> {
    let field = polynomial.modulus();
    let fixed = match dense::try_basis(&polynomial, run)? {
        Some(fixed) => fixed,
        None => basis(&polynomial, run)?,
    };
    let mut parts = vec![polynomial];
    // The constant basis vector never separates two factors.
    for separator in &fixed[1..] {
        run.check()?;
        for value in 0..field.value() {
            run.check()?;
            let difference = separator.subtract(&ModularPolynomial::constant(field, value))?;
            // Newly separated parts already have constant residue `value`.
            for index in 0..parts.len() {
                run.check()?;
                if parts[index].degree() == Some(1) {
                    continue;
                }
                let divisor = parts[index].gcd_only(&difference, run)?;
                if divisor.degree() != Some(0) && divisor.degree() != parts[index].degree() {
                    let other = parts[index].divide_exact(&divisor, run)?;
                    parts[index] = divisor;
                    parts.push(other);
                    if parts.len() == fixed.len() {
                        return Ok(parts);
                    }
                }
            }
        }
    }
    debug_assert_eq!(parts.len(), fixed.len());
    Ok(parts)
}

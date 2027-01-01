//! Linear systems `Y' = A(x) Y + g(x)` with rational coefficients, as data
//! over the field of constants: the rational solutions, and the
//! hyperexponential ones `exp(∫ w) P(x)` with a rational `w` and a vector
//! `P` of polynomials.
//!
//! Nothing here passes through a scalar equation (a cyclic vector), whose
//! coefficients would be far larger than those of the system. The exponents
//! at the poles come from [`local`]; the vector `P` from a linear system.
//! [`residual`] is the check of a solution, by multiplication alone.

pub mod local;
mod solutions;

pub use solutions::{
    HyperexponentialSpace, SystemSolutions, hyperexponential_solutions, rational_solutions,
    singular_points, system_solutions_with,
};

use verin_kernel::Error;

use crate::field::{Field, Fraction, FunctionField};

/// A square matrix of rational functions, by rows.
pub type RationalMatrix<E> = Vec<Vec<Fraction<E>>>;

/// `A Y`.
pub fn apply<K: Field>(
    f: &FunctionField<'_, K>,
    a: &RationalMatrix<K::Element>,
    y: &[Fraction<K::Element>],
) -> Result<Vec<Fraction<K::Element>>, Error> {
    a.iter()
        .map(|row| {
            let mut sum = f.zero();
            for (entry, value) in row.iter().zip(y) {
                if !f.is_zero(entry) && !f.is_zero(value) {
                    sum = f.add(&sum, &f.multiply(entry, value)?)?;
                }
            }
            Ok(sum)
        })
        .collect()
}

/// `Y' + w Y - A Y - g` for `exp(∫ w) Y` put into `Y' = A Y + exp(∫ w) g`:
/// zero exactly when it is a solution.
pub fn residual<K: Field>(
    f: &FunctionField<'_, K>,
    a: &RationalMatrix<K::Element>,
    w: &Fraction<K::Element>,
    y: &[Fraction<K::Element>],
    g: &[Fraction<K::Element>],
) -> Result<Vec<Fraction<K::Element>>, Error> {
    let image = apply(f, a, y)?;
    y.iter()
        .zip(&image)
        .enumerate()
        .map(|(index, (value, image))| {
            let slope = f.add(&f.derivative(value)?, &f.multiply(w, value)?)?;
            let rest = f.subtract(&slope, image)?;
            match g.get(index) {
                Some(right) => f.subtract(&rest, right),
                None => Ok(rest),
            }
        })
        .collect()
}

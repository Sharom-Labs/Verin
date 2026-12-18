//! Reduction by a constant radical relation r^d = a. The adapter supplies
//! coefficients in r (low to high); no numerical root or branch choice is
//! used by this core. Each exponent k = q*d + s becomes a^q * r^s.

use verin_arithmetic::ArithmeticError;
use verin_execution::Run;

use super::gaussian::Gaussian;
use super::reading::ReadingAlgebra;

pub(crate) trait RadicalAlgebra<P>: ReadingAlgebra<P> {
    fn scaled_shift(
        &self,
        coefficient: &P,
        factor: &Gaussian,
        variable: usize,
        exponent: u32,
        run: &Run,
    ) -> Result<P, ArithmeticError>;
}

pub(crate) fn reduce<P, A: RadicalAlgebra<P>>(
    algebra: &A,
    coefficients: &[P],
    variable: usize,
    degree: u32,
    radicand: &Gaussian,
    run: &Run,
) -> Result<Option<P>, ArithmeticError> {
    if degree == 0 || coefficients.len() > 4097 {
        return Ok(None);
    }
    let mut total = algebra.constant(Gaussian::ZERO);
    let mut factor = Gaussian::ONE;
    let mut residue = 0u32;
    let mut i = 0usize;
    while i < coefficients.len() {
        if residue == degree {
            factor = factor.multiply(radicand, run)?;
            residue = 0;
        }
        let term = algebra.scaled_shift(&coefficients[i], &factor, variable, residue, run)?;
        total = algebra.sum(&total, &term, run)?;
        residue += 1;
        i += 1;
    }
    Ok(Some(total))
}

//! Linear-time coefficient recurrence for a product of up to three
//! binomial factors. Derivatives of the moments can raise the exponents
//! but leave the number of distinct factors unchanged.

use super::{Complex, Error, Factor, Run, add, exact, integer, negate, product, real, scaled};

pub(super) struct MomentCoefficients {
    denominator: Vec<Complex>,
    numerator: Vec<Complex>,
    coefficients: Vec<Complex>,
}

impl MomentCoefficients {
    pub(super) fn new(factors: &[Factor], w: u64, run: &Run) -> Result<Self, Error> {
        // For f(t) = ∏(1−b_i t)^(-h_i/2), write P f′ = Q f.
        // P = ∏(1−b_i t), Q = Σ_i h_i b_i/2 ∏_(k≠i)(1−b_k t).
        let mut denominator = vec![real(1)];
        let mut numerator = Vec::new();
        for f in factors {
            mul_linear(&mut numerator, &f.base, w, run)?;
            let alpha = scaled(
                &f.base,
                &exact(integer(f.half_exponent).multiply_by_power_of_two(-1)?),
                w,
                run,
            )?;
            for (coefficient, d) in numerator.iter_mut().zip(&denominator) {
                *coefficient = add(coefficient, &product(d, &alpha, w, run)?, w)?;
            }
            mul_linear(&mut denominator, &f.base, w, run)?;
        }
        Ok(Self {
            denominator,
            numerator,
            coefficients: vec![real(1)],
        })
    }

    pub(super) fn next(&mut self, w: u64, run: &Run) -> Result<Complex, Error> {
        let j = self.coefficients.len();
        let mut sum = real(0);
        for (r, n) in self.numerator.iter().take(j).enumerate() {
            let k = j - r - 1;
            let factor = if k == 0 {
                n.clone()
            } else {
                add(
                    n,
                    &scaled(
                        &self.denominator[r + 1],
                        &exact(integer(-(k as i64))),
                        w,
                        run,
                    )?,
                    w,
                )?
            };
            sum = add(&sum, &product(&factor, &self.coefficients[k], w, run)?, w)?;
        }
        let reciprocal = exact(integer(1)).divide(&exact(integer(j as i64)), w, run)?;
        let next = scaled(&sum, &reciprocal, w, run)?;
        self.coefficients.push(next.clone());
        Ok(next)
    }
}

/// Multiply a coefficient vector in place by (1−b t).
fn mul_linear(
    coefficients: &mut Vec<Complex>,
    b: &Complex,
    w: u64,
    run: &Run,
) -> Result<(), Error> {
    coefficients.push(real(0));
    for j in (1..coefficients.len()).rev() {
        coefficients[j] = add(
            &coefficients[j],
            &negate(&product(&coefficients[j - 1], b, w, run)?),
            w,
        )?;
    }
    Ok(())
}

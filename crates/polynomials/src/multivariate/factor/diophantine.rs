//! Multivariate Diophantine equations modulo p (Geddes, Czapor, and
//! Labahn, algorithm 6.2), in coordinates shifted so every evaluation
//! point is zero: given factors `a_1..a_r` in `x, y_1..y_s`, find `sigma_i`
//! with `Σ sigma_i * Π_{j≠i} a_j = c` and `deg_x sigma_i < deg_x a_i`,
//! one power of `y_s` at a time; in `x` alone the solution comes from the
//! partial fractions of `1 / Π a_i`.

use verin_execution::Run;

use crate::multivariate::modular::ModularMultivariate;
use crate::{ModularPolynomial, PolynomialError};

/// The factors and their cofactors at each level `s` (variables `x`,
/// `y_1..y_s`; the deeper `y` set to zero), and the partial fractions of
/// the univariate level.
pub(crate) struct Levels {
    /// `factors[s][i]`: `a_i` with `y_{s+1}..` set to zero.
    factors: Vec<Vec<ModularMultivariate>>,
    /// `cofactors[s][i] = Π_{j≠i} factors[s][j]`.
    cofactors: Vec<Vec<ModularMultivariate>>,
    /// `s_i` with `Σ s_i Π_{j≠i} a_j(x) = 1` and `deg s_i < deg a_i`.
    fractions: Vec<ModularPolynomial>,
    /// The univariate factors.
    univariate: Vec<ModularPolynomial>,
    /// The degree bound in each variable.
    bounds: Vec<u32>,
}

impl Levels {
    /// Levels for `factors` in `x, y_1..y_top`. `None` when the univariate
    /// images are not pairwise coprime.
    pub(crate) fn new(
        factors: &[ModularMultivariate],
        top: usize,
        bounds: &[u32],
        run: &Run,
    ) -> Result<Option<Levels>, PolynomialError> {
        let mut by_level = vec![factors.to_vec()];
        let mut level = top;
        while level > 0 {
            run.check()?;
            let previous = &by_level[by_level.len() - 1];
            let mut lower = Vec::with_capacity(previous.len());
            for factor in previous {
                lower.push(factor.truncate(level, 0));
            }
            by_level.push(lower);
            level -= 1;
        }
        by_level.reverse();
        let mut cofactors = Vec::with_capacity(by_level.len());
        for level_factors in &by_level {
            cofactors.push(products_of_others(level_factors, run)?);
        }
        let mut univariate = Vec::with_capacity(factors.len());
        for factor in &by_level[0] {
            univariate.push(factor.to_univariate(0)?);
        }
        let mut fractions = Vec::with_capacity(factors.len());
        let mut index = 0;
        while index < univariate.len() {
            run.check()?;
            let others = cofactors[0][index].to_univariate(0)?;
            let (_, reduced) = others.divide_with_remainder(&univariate[index], run)?;
            let (gcd, inverse, _) = reduced.extended_gcd(&univariate[index], run)?;
            if gcd.degree() != Some(0) {
                return Ok(None);
            }
            fractions.push(inverse);
            index += 1;
        }
        Ok(Some(Levels {
            factors: by_level,
            cofactors,
            fractions,
            univariate,
            bounds: bounds.to_vec(),
        }))
    }

    /// The solution at level `level` for right side `c`.
    pub(crate) fn solve(
        &self,
        c: &ModularMultivariate,
        level: usize,
        run: &Run,
    ) -> Result<Vec<ModularMultivariate>, PolynomialError> {
        run.check()?;
        let count = c.variable_count;
        if level == 0 {
            let right = c.to_univariate(0)?;
            let mut result = Vec::with_capacity(self.univariate.len());
            let mut index = 0;
            while index < self.univariate.len() {
                let product = right.multiply(&self.fractions[index], run)?;
                let (_, remainder) = product.divide_with_remainder(&self.univariate[index], run)?;
                result.push(ModularMultivariate::from_univariate(&remainder, count, 0));
                index += 1;
            }
            return Ok(result);
        }
        let mut sigma = self.solve(&c.truncate(level, 0), level - 1, run)?;
        let mut error = c.subtract(&self.combination(&sigma, level, run)?);
        let mut power = 1;
        while power <= self.bounds[level] && !error.is_zero() {
            run.check()?;
            let coefficient = error.coefficient_in(level, power);
            if !coefficient.is_zero() {
                let mut delta = self.solve(&coefficient, level - 1, run)?;
                let mut index = 0;
                while index < delta.len() {
                    delta[index] = delta[index].shift_up(level, power);
                    sigma[index] = sigma[index].add(&delta[index]);
                    index += 1;
                }
                error = error.subtract(&self.combination(&delta, level, run)?);
            }
            power += 1;
        }
        Ok(sigma)
    }

    /// `Σ sigma_i * cofactors[level][i]`.
    fn combination(
        &self,
        sigma: &[ModularMultivariate],
        level: usize,
        run: &Run,
    ) -> Result<ModularMultivariate, PolynomialError> {
        let first = &self.factors[level][0];
        let mut sum = ModularMultivariate::zero(first.modulus, first.variable_count);
        let mut index = 0;
        while index < sigma.len() {
            sum = sum.add(&sigma[index].multiply(&self.cofactors[level][index], run)?);
            index += 1;
        }
        Ok(sum)
    }
}

/// `Π_{j≠i} factors[j]` for each `i`, from prefix and suffix products.
pub(crate) fn products_of_others(
    factors: &[ModularMultivariate],
    run: &Run,
) -> Result<Vec<ModularMultivariate>, PolynomialError> {
    let count = factors.len();
    let first = &factors[0];
    let one = ModularMultivariate::constant(first.modulus, first.variable_count, 1);
    let mut prefixes = Vec::with_capacity(count + 1);
    prefixes.push(one.clone());
    let mut index = 0;
    while index < count {
        let next = prefixes[index].multiply(&factors[index], run)?;
        prefixes.push(next);
        index += 1;
    }
    let mut result = vec![one.clone(); count];
    let mut suffix = one;
    let mut index = count;
    while index > 0 {
        index -= 1;
        result[index] = prefixes[index].multiply(&suffix, run)?;
        suffix = suffix.multiply(&factors[index], run)?;
    }
    Ok(result)
}

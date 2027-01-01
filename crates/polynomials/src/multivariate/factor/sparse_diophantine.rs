//! Multivariate Diophantine equations modulo p by sparse interpolation
//! (Monagan and Tuncer, "Using sparse interpolation in Hensel lifting",
//! 2016): `Σ σ_i Π_{j≠i} a_j = c` with `deg_x σ_i < deg_x a_i`, when the
//! monomials of the `σ_i` can be guessed.
//!
//! At the powers of one point for every variable but `x`, each equation is
//! univariate and has one solution, given by partial fractions. A
//! coefficient of `σ_i` in `x` with `t` guessed monomials follows from `t`
//! such solutions. The caller checks the result in the equation, so a wrong
//! guess costs time only.

use verin_execution::Run;
use verin_number_theory::Modulus;

use crate::multivariate::gcd::modular::evaluation_point;
use crate::multivariate::modular::ModularMultivariate;
use crate::multivariate::sparse_interpolation::{
    advance, monomial_value, solve_power_sums, term_values, univariate_image,
};
use crate::{ModularPolynomial, PolynomialError};

/// Guessed monomials for one power of `x` beyond which the interpolation,
/// quadratic in their number, is not tried.
const MAXIMUM_TERMS: usize = 4096;

/// The exponent vectors guessed for one `σ_i`, without repetition.
pub(super) type Form = Vec<Vec<u32>>;

/// The equations' left sides, with their images at the points used so far.
pub(super) struct SparseEquations {
    modulus: Modulus,
    variable_count: usize,
    /// The point `β` for the variables after `x`.
    point: Vec<u64>,
    factors: Vec<ModularMultivariate>,
    /// Each factor's monomials at `β` and at the next power to be used.
    base: Vec<Vec<u64>>,
    next: Vec<Vec<u64>>,
    images: Vec<Image>,
    /// Some power of `β` gave an image that is not coprime or loses a
    /// degree; the powers must be consecutive, so no more are used.
    exhausted: bool,
}

/// The factors at one power of `β`, with the inverse of the product of the
/// others modulo each.
struct Image {
    factors: Vec<ModularPolynomial>,
    inverses: Vec<ModularPolynomial>,
}

impl SparseEquations {
    /// For factors in `x = x_0` and `x_1..x_level`.
    pub(super) fn new(factors: &[ModularMultivariate], level: usize) -> SparseEquations {
        let modulus = factors[0].modulus;
        let point: Vec<u64> = (1..=level)
            .map(|variable| evaluation_point(modulus, 977 + variable as u64))
            .collect();
        let base: Vec<Vec<u64>> = factors
            .iter()
            .map(|factor| term_values(factor, &point, modulus))
            .collect();
        SparseEquations {
            modulus,
            variable_count: factors[0].variable_count,
            point,
            factors: factors.to_vec(),
            next: base.clone(),
            base,
            images: Vec::new(),
            exhausted: false,
        }
    }

    /// The `σ_i` with the monomials of `forms`, or `None` when the images
    /// contradict them or the points don't serve.
    pub(super) fn solve(
        &mut self,
        right: &ModularMultivariate,
        forms: &[Form],
        run: &Run,
    ) -> Result<Option<Vec<ModularMultivariate>>, PolynomialError> {
        let Some(groups) = self.groups(forms) else {
            return Ok(None);
        };
        let widest = groups.iter().flatten().map(Vec::len).max().unwrap_or(0);
        if widest == 0 || widest > MAXIMUM_TERMS {
            return Ok(None);
        }
        // One more point than unknowns exposes most wrong forms.
        let count = widest + 1;
        if !self.extend(count, run)? {
            return Ok(None);
        }
        let modulus = self.modulus;
        let base = term_values(right, &self.point, modulus);
        let mut values = base.clone();
        // solutions[i][j]: the image of σ_i at β^(j + 1).
        let mut solutions: Vec<Vec<ModularPolynomial>> =
            vec![Vec::with_capacity(count); self.factors.len()];
        for image in &self.images[..count] {
            run.check()?;
            let right = univariate_image(right, &values, modulus);
            for ((factor, inverse), solution) in image
                .factors
                .iter()
                .zip(&image.inverses)
                .zip(&mut solutions)
            {
                let (_, reduced) = right.divide_with_remainder(factor, run)?;
                let product = reduced.multiply_fast(inverse, run)?;
                let (_, remainder) = product.divide_with_remainder(factor, run)?;
                solution.push(remainder);
            }
            advance(&mut values, &base, modulus);
        }
        let mut result = Vec::with_capacity(self.factors.len());
        for (groups, solution) in groups.iter().zip(&solutions) {
            let Some(terms) = self.interpolate(groups, solution, run)? else {
                return Ok(None);
            };
            result.push(terms);
        }
        Ok(Some(result))
    }

    /// Each form by powers of `x`, or `None` when a monomial has too high a
    /// power.
    fn groups<'a>(&self, forms: &'a [Form]) -> Option<Vec<Vec<Vec<&'a [u32]>>>> {
        let mut result = Vec::with_capacity(forms.len());
        for (form, factor) in forms.iter().zip(&self.factors) {
            let mut groups = vec![Vec::new(); factor.degree_in(0) as usize];
            for exponents in form {
                groups
                    .get_mut(exponents[0] as usize)?
                    .push(exponents.as_slice());
            }
            result.push(groups);
        }
        Some(result)
    }

    /// Makes images at the first `count` powers of `β`; `false` when they
    /// don't serve.
    fn extend(&mut self, count: usize, run: &Run) -> Result<bool, PolynomialError> {
        while self.images.len() < count && !self.exhausted {
            run.check()?;
            let mut factors = Vec::with_capacity(self.factors.len());
            for (factor, values) in self.factors.iter().zip(&self.next) {
                let image = univariate_image(factor, values, self.modulus);
                if image.degree() != Some(factor.degree_in(0) as usize) {
                    self.exhausted = true;
                }
                factors.push(image);
            }
            if self.exhausted {
                break;
            }
            let Some(inverses) = inverses_of_others(&factors, run)? else {
                self.exhausted = true;
                break;
            };
            self.images.push(Image { factors, inverses });
            for (values, base) in self.next.iter_mut().zip(&self.base) {
                advance(values, base, self.modulus);
            }
        }
        Ok(self.images.len() >= count)
    }

    /// One `σ_i` from its images, power by power of `x`.
    fn interpolate(
        &self,
        groups: &[Vec<&[u32]>],
        images: &[ModularPolynomial],
        run: &Run,
    ) -> Result<Option<ModularMultivariate>, PolynomialError> {
        let mut terms = Vec::new();
        for (power, group) in groups.iter().enumerate() {
            let sums: Vec<u64> = images
                .iter()
                .map(|image| image.coefficient(power))
                .collect();
            let nodes: Vec<u64> = group
                .iter()
                .map(|exponents| monomial_value(exponents, &self.point, self.modulus))
                .collect();
            let Some(solution) = solve_power_sums(&nodes, &sums, self.modulus, run)? else {
                return Ok(None);
            };
            for (exponents, value) in group.iter().zip(solution) {
                if value != 0 {
                    terms.push((exponents.to_vec(), value));
                }
            }
        }
        Ok(Some(ModularMultivariate::from_terms(
            self.modulus,
            self.variable_count,
            terms,
        )))
    }
}

/// `1 / Π_{j≠i} factors[j]` modulo each `factors[i]`, or `None` when they
/// are not pairwise coprime.
fn inverses_of_others(
    factors: &[ModularPolynomial],
    run: &Run,
) -> Result<Option<Vec<ModularPolynomial>>, PolynomialError> {
    let mut result = Vec::with_capacity(factors.len());
    for (index, factor) in factors.iter().enumerate() {
        let mut others = ModularPolynomial::constant(factor.modulus(), 1);
        for (other_index, other) in factors.iter().enumerate() {
            if other_index != index {
                let (_, other) = other.divide_with_remainder(factor, run)?;
                let product = others.multiply_fast(&other, run)?;
                (_, others) = product.divide_with_remainder(factor, run)?;
            }
        }
        let (gcd, inverse, _) = others.extended_gcd(factor, run)?;
        if gcd.degree() != Some(0) {
            return Ok(None);
        }
        result.push(inverse);
    }
    Ok(Some(result))
}

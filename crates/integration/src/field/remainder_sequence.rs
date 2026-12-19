//! The Euclidean gcd over `ℚ(p₁, …, pₖ)[x]` through the primitive
//! remainder sequence in `ℤ[p₁, …, pₖ, x]`.
//!
//! Over the parameter field the Euclidean algorithm keeps every
//! coefficient of every remainder in lowest terms, a multivariate gcd per
//! field operation on fractions whose numerators and denominators grow
//! with each step. The primitive sequence keeps integer polynomials:
//! `Sᵢ₊₁ = prem(Sᵢ₋₁, Sᵢ) / cᵢ₊₁`, `cᵢ₊₁` the content in the parameters,
//! one gcd of coefficients per step.
//!
//! The Euclidean remainders are still known exactly: `rᵢ = λᵢ Sᵢ`. With
//! `r₀ = λ₀ S₀` and `r₁ = λ₁ S₁`, dividing by a multiple of `S₁` leaves the
//! same remainder, so `rem(r₀, r₁) = λ₀ rem(S₀, S₁) =
//! λ₀ c₂ S₂ / lc(S₁)^(d + 1)`, `d` the drop in degree. Each `λᵢ` is a
//! product of powers of the contents, leading coefficients, and the
//! inputs' denominators, kept factored; refining the factors until those
//! in the numerator are coprime to those in the denominator gives
//! `lc(rᵢ)` in lowest terms. The conditions recorded are then those of the
//! Euclidean algorithm, in its order: the numerator of every `lc(rᵢ)`,
//! `i ≥ 1`, which it inverts to divide by `rᵢ`.

use verin_kernel::{Error, Integer, Rational};
use verin_polynomials::{Monomial, MultivariateIntegerPolynomial as Integral, PolynomialError};

use super::Field;
use super::parameters::{ORDER, ParameterField, ParameterFraction};
use crate::polynomial::Polynomial;
use crate::polynomial_error;

type FieldPolynomial = Polynomial<ParameterFraction>;

/// `c · Π fᵢ^eᵢ`: `c` rational, each `fᵢ` a primitive polynomial in the
/// parameters with a positive leading term, distinct, `eᵢ ≠ 0`.
#[derive(Clone)]
struct Factored {
    constant: Rational,
    factors: Vec<(Integral, i64)>,
}

impl ParameterField<'_, '_> {
    /// The monic gcd of `a` and `b`, recording what the Euclidean
    /// `gcd(a, b)` records; `None` where that algorithm is as fast (no
    /// parameters, a constant operand) or a division is unexpectedly
    /// inexact.
    pub(super) fn remainder_sequence_gcd(
        &self,
        a: &FieldPolynomial,
        b: &FieldPolynomial,
    ) -> Result<Option<FieldPolynomial>, Error> {
        if self.count == 0 || a.degree_or_zero() == 0 || b.degree_or_zero() == 0 {
            return Ok(None);
        }
        let mut leads = Vec::new();
        let found = if a.degree() < b.degree() {
            // The first division leaves `a` as the remainder.
            leads.push(b.leading_coefficient(self).numerator);
            self.sequence(b, a, &mut leads)?
        } else {
            self.sequence(a, b, &mut leads)?
        };
        let Some(gcd) = found else {
            return Ok(None);
        };
        for lead in &leads {
            self.record(lead);
        }
        Ok(Some(gcd))
    }

    /// The sequence from `r₀`, `r₁` (`deg r₀ ≥ deg r₁ ≥ 1`), pushing the
    /// numerator of `lc(rᵢ)` for `i ≥ 1`; the last nonzero remainder, monic.
    fn sequence(
        &self,
        r0: &FieldPolynomial,
        r1: &FieldPolynomial,
        leads: &mut Vec<Integral>,
    ) -> Result<Option<FieldPolynomial>, Error> {
        let run = self.ctx.run();
        let x = self.count;
        let (mut previous, previous_denominator) = self.integral(r0)?;
        let (mut current, current_denominator) = self.integral(r1)?;
        leads.push(r1.leading_coefficient(self).numerator);
        let mut previous_scale = self.factored(&[(previous_denominator, -1)])?;
        let mut current_scale = self.factored(&[(current_denominator, -1)])?;
        loop {
            self.check()?;
            let gap = (degree(&previous, x) - degree(&current, x)) as i64;
            let remainder = previous
                .pseudo_remainder(&current, x, run)
                .map_err(polynomial_error)?;
            if remainder.is_zero() {
                break;
            }
            let content = self.parameter_content(&remainder)?;
            let Some(next) = exact(self, &remainder, &lift(&content, x)?)? else {
                return Ok(None);
            };
            // λ₊ = λ₋ c / lc(S)^(gap + 1).
            let next_scale = self.times(
                &previous_scale,
                &[(content, 1), (lead(&current, x)?, -(gap + 1))],
            )?;
            let next_lead = self.times(&next_scale, &[(lead(&next, x)?, 1)])?;
            leads.push(self.numerator(&next_lead)?);
            previous = current;
            previous_scale = current_scale;
            current = next;
            current_scale = next_scale;
        }
        // monic(λ S) = S / lc(S).
        let gamma = lead(&current, x)?;
        let mut coefficients = Vec::new();
        for power in 0..=degree(&current, x) {
            let c = coefficient(&current, x, power)?;
            coefficients.push(if c.is_zero() {
                self.zero()
            } else {
                self.polynomial_fraction(c, gamma.clone())?
            });
        }
        Ok(Some(Polynomial::new(self, coefficients)))
    }

    /// `(P, L)` with `p = P / L`, `P` integral in the parameters and `x`
    /// (the last variable) and `L` the lcm of the denominators.
    fn integral(&self, p: &FieldPolynomial) -> Result<(Integral, Integral), Error> {
        let run = self.ctx.run();
        let mut common = Integral::constant(self.count, ORDER, Integer::ONE);
        for c in p.coefficients() {
            if c.numerator.is_zero() || c.denominator == common {
                continue;
            }
            let (_, _, rest) = common.gcd(&c.denominator, run).map_err(polynomial_error)?;
            common = common.multiply(&rest, run).map_err(polynomial_error)?;
        }
        let mut terms = Vec::new();
        for (power, c) in p.coefficients().iter().enumerate() {
            if c.numerator.is_zero() {
                continue;
            }
            let scaled = if c.denominator == common {
                c.numerator.clone()
            } else {
                let factor = common
                    .divide_exact(&c.denominator, run)
                    .map_err(polynomial_error)?;
                c.numerator
                    .multiply(&factor, run)
                    .map_err(polynomial_error)?
            };
            for (monomial, value) in scaled.terms() {
                let mut exponents = monomial.exponents().to_vec();
                exponents.push(power as u32);
                terms.push((Monomial::new(exponents), value.clone()));
            }
        }
        let integral = Integral::new(self.count + 1, ORDER, terms).map_err(polynomial_error)?;
        Ok((integral, common))
    }

    /// The gcd of the coefficients in `x` of nonzero `p`, a polynomial
    /// in the parameters with a positive leading term.
    fn parameter_content(&self, p: &Integral) -> Result<Integral, Error> {
        let run = self.ctx.run();
        let x = self.count;
        let mut parts = (0..=degree(p, x))
            .map(|power| coefficient(p, x, power))
            .collect::<Result<Vec<_>, _>>()?;
        parts.retain(|part| !part.is_zero());
        parts.sort_by_key(|part| part.terms().len());
        let mut content = parts[0].clone();
        for part in &parts[1..] {
            if is_one(&content) {
                break;
            }
            if exact(self, part, &content)?.is_none() {
                content = part.gcd(&content, run).map_err(polynomial_error)?.0;
            }
        }
        if content.leading_term().is_some_and(|(_, c)| c.is_negative()) {
            content = content.negate();
        }
        Ok(content)
    }

    fn factored(&self, factors: &[(Integral, i64)]) -> Result<Factored, Error> {
        let one = Factored {
            constant: Rational::from_integer(Integer::ONE),
            factors: Vec::new(),
        };
        self.times(&one, factors)
    }

    /// `a · Π fᵢ^eᵢ`, each `fᵢ` nonzero, refined so that every factor with
    /// a positive exponent is coprime to every factor with a negative one.
    fn times(&self, a: &Factored, factors: &[(Integral, i64)]) -> Result<Factored, Error> {
        let run = self.ctx.run();
        let mut result = a.clone();
        for (f, e) in factors {
            if *e == 0 {
                continue;
            }
            let content = f.content(run)?;
            let mut primitive = divide_integer(self, f, &content)?;
            let mut content = Rational::from_integer(content);
            if primitive
                .leading_term()
                .is_some_and(|(_, c)| c.is_negative())
            {
                primitive = primitive.negate();
                content = content.negate();
            }
            for _ in 0..e.unsigned_abs() {
                result.constant = if *e > 0 {
                    result.constant.multiply(&content, run)?
                } else {
                    result.constant.divide(&content, run)?
                };
            }
            push(&mut result.factors, primitive, *e);
        }
        // Refine opposite pairs until coprime: f^e g^k with f = c u and
        // g = c v is c^(e + k) u^e v^k.
        'refine: loop {
            self.check()?;
            for i in 0..result.factors.len() {
                for j in i + 1..result.factors.len() {
                    let (ei, ej) = (result.factors[i].1, result.factors[j].1);
                    if (ei > 0) == (ej > 0) {
                        continue;
                    }
                    let (common, u, v) = result.factors[i]
                        .0
                        .gcd(&result.factors[j].0, run)
                        .map_err(polynomial_error)?;
                    if is_one(&common) {
                        continue;
                    }
                    let mut factors = std::mem::take(&mut result.factors);
                    factors.remove(j);
                    factors.remove(i);
                    for (f, e) in [(common, ei + ej), (u, ei), (v, ej)] {
                        push(&mut factors, f, e);
                    }
                    result.factors = factors;
                    continue 'refine;
                }
            }
            return Ok(result);
        }
    }

    /// The numerator of `a` in lowest terms, up to sign.
    fn numerator(&self, a: &Factored) -> Result<Integral, Error> {
        let run = self.ctx.run();
        let mut numerator = Integral::constant(self.count, ORDER, a.constant.numerator().clone());
        for (f, e) in &a.factors {
            if *e > 0 {
                numerator = numerator
                    .multiply(&power(self, f, *e as usize)?, run)
                    .map_err(polynomial_error)?;
            }
        }
        Ok(numerator)
    }
}

/// Adds `f^e` to distinct factors, merging an equal one and dropping units.
fn push(factors: &mut Vec<(Integral, i64)>, f: Integral, e: i64) {
    if e == 0 || is_one(&f) {
        return;
    }
    if let Some(entry) = factors.iter_mut().find(|(g, _)| *g == f) {
        entry.1 += e;
        factors.retain(|(_, e)| *e != 0);
        return;
    }
    factors.push((f, e));
}

fn is_one(p: &Integral) -> bool {
    matches!(p.terms(), [(monomial, c)] if monomial.total_degree() == 0 && *c == Integer::ONE)
}

/// `a / b` when `b` divides `a`.
fn exact(
    k: &ParameterField<'_, '_>,
    a: &Integral,
    b: &Integral,
) -> Result<Option<Integral>, Error> {
    match a.divide_exact(b, k.ctx.run()) {
        Ok(quotient) => Ok(Some(quotient)),
        Err(PolynomialError::NotDivisible) => Ok(None),
        Err(error) => Err(polynomial_error(error)),
    }
}

/// `p / value`, exact (`value` the content of `p`).
fn divide_integer(
    k: &ParameterField<'_, '_>,
    p: &Integral,
    value: &Integer,
) -> Result<Integral, Error> {
    let run = k.ctx.run();
    let terms = p
        .terms()
        .iter()
        .map(|(monomial, c)| Ok((monomial.clone(), c.divide_floor(value, run)?.0)))
        .collect::<Result<Vec<_>, Error>>()?;
    Integral::new(p.variable_count(), ORDER, terms).map_err(polynomial_error)
}

fn degree(p: &Integral, x: usize) -> usize {
    p.terms()
        .iter()
        .map(|(monomial, _)| monomial.exponents()[x] as usize)
        .max()
        .unwrap_or(0)
}

/// The coefficient of `x^power`, in the parameters' ring.
fn coefficient(p: &Integral, x: usize, power: usize) -> Result<Integral, Error> {
    let terms = p
        .terms()
        .iter()
        .filter(|(monomial, _)| monomial.exponents()[x] as usize == power)
        .map(|(monomial, value)| {
            let mut exponents = monomial.exponents().to_vec();
            exponents.remove(x);
            (Monomial::new(exponents), value.clone())
        })
        .collect();
    Integral::new(x, ORDER, terms).map_err(polynomial_error)
}

fn lead(p: &Integral, x: usize) -> Result<Integral, Error> {
    coefficient(p, x, degree(p, x))
}

/// A polynomial in the parameters, in the ring with `x`.
fn lift(p: &Integral, x: usize) -> Result<Integral, Error> {
    let terms = p
        .terms()
        .iter()
        .map(|(monomial, value)| {
            let mut exponents = monomial.exponents().to_vec();
            exponents.insert(x, 0);
            (Monomial::new(exponents), value.clone())
        })
        .collect();
    Integral::new(x + 1, ORDER, terms).map_err(polynomial_error)
}

fn power(k: &ParameterField<'_, '_>, p: &Integral, n: usize) -> Result<Integral, Error> {
    let run = k.ctx.run();
    let mut result = Integral::constant(p.variable_count(), ORDER, Integer::ONE);
    for _ in 0..n {
        result = result.multiply(p, run).map_err(polynomial_error)?;
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    //! The sequence against Euclid's algorithm itself: the same gcd and the
    //! same conditions, in the same order.

    use std::sync::Arc;

    use verin_execution::Run;
    use verin_kernel::{Rational, RegistryBuilder, Settings, Workspace};

    use super::{FieldPolynomial, ParameterField};
    use crate::field::Field;
    use crate::polynomial::{Polynomial, euclidean_gcd, multiply};

    /// A small deterministic generator (xorshift).
    struct Generator(u64);

    impl Generator {
        fn below(&mut self, bound: u64) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0 % bound
        }
    }

    /// `c₀ + Σ cᵢ pᵢ` over a parameter or 1, small integers `cᵢ`, some zero.
    fn element(k: &ParameterField<'_, '_>, generator: &mut Generator) -> super::ParameterFraction {
        let mut value = k.zero();
        for index in 0..=k.count {
            let c = generator.below(5) as i64 - 2;
            if c == 0 {
                continue;
            }
            let c = k.rational(&Rational::from_integer(verin_kernel::Integer::from_i64(c)));
            let term = if index == k.count {
                c
            } else {
                k.multiply(&c, &k.parameter(index).unwrap()).unwrap()
            };
            value = k.add(&value, &term).unwrap();
        }
        if generator.below(4) == 0 {
            let divisor = k
                .parameter(generator.below(k.count as u64) as usize)
                .unwrap();
            value = k.divide(&value, &divisor).unwrap();
        }
        value
    }

    /// A product of linear factors `u + v x`, some repeated.
    fn product(
        k: &ParameterField<'_, '_>,
        generator: &mut Generator,
        factors: &[FieldPolynomial],
        extra: usize,
    ) -> FieldPolynomial {
        let mut result = Polynomial::constant(k, k.one());
        for factor in factors {
            result = multiply(k, &result, factor).unwrap();
        }
        for _ in 0..extra {
            let factor = Polynomial::new(k, vec![element(k, generator), element(k, generator)]);
            result = multiply(k, &result, &factor).unwrap();
        }
        result
    }

    #[test]
    fn property_same_gcd_and_conditions_as_euclid() {
        let registry = Arc::new(RegistryBuilder::new().finish(&[]).unwrap());
        let workspace = Workspace::new(registry);
        let run = Run::unlimited();
        workspace
            .run(Arc::new(Settings::default()), &run, |ctx| {
                let mut generator = Generator(0x5eed_1234_abcd);
                let mut compared = 0;
                // Small: Euclid's algorithm itself is what is slow.
                for case in 0..16 {
                    let k = ParameterField::new(ctx, 2 + case % 2);
                    k.recording.set(true);
                    let shared: Vec<FieldPolynomial> = (0..generator.below(3))
                        .map(|_| {
                            Polynomial::new(
                                &k,
                                vec![element(&k, &mut generator), element(&k, &mut generator)],
                            )
                        })
                        .collect();
                    let extra = 1 + generator.below(2) as usize;
                    let a = product(&k, &mut generator, &shared, extra);
                    let extra = 1 + generator.below(2) as usize;
                    let b = product(&k, &mut generator, &shared, extra);
                    // Building the inputs inverted elements too.
                    k.conditions.take();
                    let euclid = euclidean_gcd(&k, &a, &b)?;
                    let conditions = k.conditions.take();
                    let Some(sequence) = k.remainder_sequence_gcd(&a, &b)? else {
                        continue;
                    };
                    assert_eq!(sequence, euclid, "case {case}");
                    assert_eq!(*k.conditions.borrow(), conditions, "case {case}");
                    compared += 1;
                }
                assert!(compared >= 8, "only {compared} cases compared");
                Ok::<_, verin_kernel::Error>(())
            })
            .unwrap();
    }
}

//! The parametric logarithmic derivative problem (Bronstein, *Symbolic
//! Integration I*, 2nd ed., sections 5.12 and 7.3), decided exactly.
//!
//! The book's procedure compares a few coefficients first, and states that
//! it is a heuristic where they don't decide (section 7.3); the complete
//! method there goes through a structure theorem. Here residues do it. Write
//! `t` for the top generator, a primitive or an exponential, and `v` for an
//! element with
//!
//! `v = Dz/z`, `z = θ Πⱼ pⱼ^(eⱼ)`
//!
//! with `pⱼ` monic irreducible in `t`, `eⱼ` rational, and `θ` in the field
//! below times a power of `t` if `t` is an exponential. This holds exactly
//! if
//!
//! - the Hermite part of `v` is 0 (a logarithmic derivative has simple
//!   normal poles only),
//! - the residue of `v` at each `pⱼ` is the rational number `eⱼ`
//!   (Bronstein, section 4.4: the residue of `Dz/z` at a normal `p` is the
//!   order of `z` there),
//! - there is no polynomial part of positive degree and no special pole,
//! - what remains, an element of the field below, is a logarithmic
//!   derivative there, plus a rational multiple of the rate of `t` if `t`
//!   is an exponential; over the constants it is 0.
//!
//! All conditions are linear in `v` and the unknown rational numbers, so
//! they also decide which rational combinations of several elements are
//! logarithmic derivatives of radicals. Each answer names `z`, and
//! [`Tower::confirms`] multiplies it out.
use super::certificate::LogarithmicDerivative;
use super::*;

/// An unknown besides the coefficients of the given elements.
enum Unknown<E> {
    /// The exponent of an exponential generator.
    Power(usize),
    /// The exponent of an irreducible polynomial in one generator.
    Factor(usize, Polynomial<E>),
}

/// The simple part `a/d` of a value and `Dd`.
struct SimplePart<E> {
    a: Polynomial<E>,
    d: Polynomial<E>,
    motion: Polynomial<E>,
}

impl<C: Scalars> Tower<'_, C> {
    /// A basis of the rational `λ` for which `Σ λᵢ values[i]` is a rational
    /// multiple of a logarithmic derivative in the tower of this height. If
    /// a denominator is too large to factor, its residues are left out, and
    /// the conditions are only necessary.
    pub(super) fn combinations(
        &self,
        height: usize,
        values: Vec<C::Element>,
    ) -> Outcome<Vec<Vec<Rational>>> {
        if self.generators[..height]
            .iter()
            .any(|g| g.kind == Kind::Tangent)
        {
            let values: Vec<_> = values
                .into_iter()
                .map(|v| Polynomial::constant(self.field, v))
                .collect();
            return C::complex_combinations(self, height, &values);
        }
        Ok(self
            .logarithmic_derivatives(height, values)?
            .into_iter()
            .map(|found| found.weights)
            .collect())
    }

    fn logarithmic_derivatives(
        &self,
        height: usize,
        mut values: Vec<C::Element>,
    ) -> Outcome<Vec<LogarithmicDerivative<C::Element>>> {
        let k = self.field;
        let count = values.len();
        let given = values.clone();
        let mut conditions = vec![Vec::new(); count];
        let mut unknowns = Vec::new();
        let mut exact = true;
        for axis in (0..height).rev() {
            k.check()?;
            let reduced = values
                .iter()
                .map(|v| self.reduce(axis, v))
                .collect::<Result<Vec<_>, _>>()?;
            let (simple, factors) = match self.simple_parts(axis, &reduced)? {
                Some(found) => found,
                None => {
                    exact = false;
                    (Vec::new(), Vec::new())
                }
            };
            for (i, (part, row)) in reduced.iter().zip(&mut conditions).enumerate() {
                let constant = part.polynomial.coefficient(k, 0);
                let growing = p::subtract(
                    k,
                    &part.polynomial,
                    &Polynomial::constant(k, constant.clone()),
                )?;
                row.push(self.assemble(axis, &growing)?);
                row.push(part.exact.clone());
                let special = match self.special(axis) {
                    Some(prime) => {
                        let power = p::power(k, &prime, part.order as u32)?;
                        self.quotient(axis, &part.principal, &power)?
                    }
                    None => k.zero(),
                };
                row.push(special);
                for factor in &factors {
                    let residue = match simple.get(i) {
                        Some(Some(part)) => self.residue(part, factor)?,
                        _ => Polynomial::zero(),
                    };
                    for power in 0..factor.degree_or_zero() {
                        row.push(residue.coefficient(k, power));
                    }
                }
                values[i] = constant;
            }
            // The unknown exponents take part from here on.
            let length = conditions.first().map_or(0, Vec::len);
            let residues: usize = factors.iter().map(Polynomial::degree_or_zero).sum();
            let mut place = length - residues;
            for factor in factors {
                let mut row = vec![k.zero(); length];
                row[place] = k.one();
                place += factor.degree_or_zero();
                conditions.push(row);
                // Its derivative below is a multiple of the rate of `t`,
                // which is an unknown of its own.
                values.push(k.zero());
                unknowns.push(Unknown::Factor(axis, factor));
            }
            let generator = &self.generators[axis];
            if generator.kind == Kind::Exponential {
                conditions.push(vec![k.zero(); length]);
                values.push(generator.rate.clone());
                unknowns.push(Unknown::Power(axis));
            }
        }
        for (value, row) in values.into_iter().zip(&mut conditions) {
            row.push(value);
        }
        if self.letters.any() {
            self.letters.keep(Use::Independent(
                conditions
                    .iter()
                    .map(|row| row.iter().flat_map(|f| k.components(f)).collect())
                    .collect(),
            ));
        }
        let mut found = Vec::new();
        for relation in k.relations(&conditions)? {
            let (weights, exponents) = relation.split_at(count);
            if weights.iter().all(Rational::is_zero) {
                // The rates of the tower alone are related, against its
                // admission.
                return Err(Stop::Unsupported);
            }
            let found_one = self.name_argument(weights, &unknowns, exponents)?;
            if exact && !self.confirms(&given, &found_one)? {
                return Err(crate::internal("a logarithmic derivative is wrong").into());
            }
            found.push(found_one);
        }
        Ok(found)
    }

    /// The simple parts of several values and the irreducible factors of
    /// their denominators; `None` if one is too large.
    #[allow(clippy::type_complexity)]
    fn simple_parts(
        &self,
        axis: usize,
        reduced: &[super::tower::Reduced<C::Element>],
    ) -> Outcome<
        Option<(
            Vec<Option<SimplePart<C::Element>>>,
            Vec<Polynomial<C::Element>>,
        )>,
    > {
        let k = self.field;
        let mut simple = Vec::with_capacity(reduced.len());
        let mut factors = Vec::new();
        for part in reduced {
            if part.proper.is_zero() {
                simple.push(None);
                continue;
            }
            let (a, d) = rational::lowest_terms(k, &part.proper, &part.squarefree)?;
            if d.degree_or_zero() > LARGEST_RESULTANT {
                return Ok(None);
            }
            self.letters.keep(Use::Irreducible(
                d.coefficients().iter().map(|c| k.components(c)).collect(),
            ));
            for factor in k.normal_factors(&d)? {
                if !factors.contains(&factor) {
                    factors.push(factor);
                }
            }
            let motion = self.derive_polynomial(axis, &d)?;
            simple.push(Some(SimplePart { a, d, motion }));
        }
        Ok(Some((simple, factors)))
    }

    /// `a/Dd` modulo an irreducible factor of `d`, or 0 if it is none.
    fn residue(
        &self,
        part: &SimplePart<C::Element>,
        factor: &Polynomial<C::Element>,
    ) -> Result<Polynomial<C::Element>, Error> {
        let k = self.field;
        let reduce =
            |poly: &Polynomial<C::Element>| p::divide_with_remainder(k, poly, factor).map(|x| x.1);
        if !reduce(&part.d)?.is_zero() {
            return Ok(Polynomial::zero());
        }
        let (inverse, _) = p::half_extended_gcd(k, &reduce(&part.motion)?, factor)?;
        reduce(&p::multiply(k, &reduce(&part.a)?, &inverse)?)
    }

    /// `z` from a relation. In `Σ λᵢ vᵢ + Σ μₚ + ν η = 0` the exponent of a
    /// factor `p` is `−μₚ`. Since `Dp/p` is `deg(p) η` plus a proper
    /// fraction for an exponential, the exponent of `t` is
    /// `−ν − Σ deg(p) (−μₚ)`.
    fn name_argument(
        &self,
        weights: &[Rational],
        unknowns: &[Unknown<C::Element>],
        exponents: &[Rational],
    ) -> Outcome<LogarithmicDerivative<C::Element>> {
        let k = self.field;
        let run = k.ctx().run();
        let mut factors: Vec<(usize, Polynomial<C::Element>, Rational)> = Vec::new();
        for (unknown, exponent) in unknowns.iter().zip(exponents) {
            let exponent = exponent.negate();
            match unknown {
                Unknown::Factor(axis, factor) => {
                    if !exponent.is_zero() {
                        factors.push((*axis, factor.clone(), exponent));
                    }
                }
                Unknown::Power(axis) => {
                    let mut power = exponent;
                    for (_, factor, e) in factors.iter().filter(|(a, _, _)| a == axis) {
                        let degree = Integer::from_i64(factor.degree_or_zero() as i64);
                        let share = e
                            .multiply(&Rational::from_integer(degree), run)
                            .map_err(Error::from)?;
                        power = power.add(&share.negate(), run).map_err(Error::from)?;
                    }
                    if !power.is_zero() {
                        factors.push((*axis, Polynomial::monomial(k, k.one(), 1), power));
                    }
                }
            }
        }
        Ok(LogarithmicDerivative {
            weights: weights.to_vec(),
            factors,
        })
    }
}

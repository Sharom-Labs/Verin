//! All solutions of the parametric Risch equation, one level at a time.
use super::tower::split_power;
use super::*;

/// One element of a basis: `D value + f value = Σ constants[j] rights[j]`.
#[derive(Clone, Debug)]
pub(super) struct Solution<E> {
    pub(super) value: E,
    /// Elements of the constants ℚ(letters) of `K`.
    pub(super) constants: Vec<F>,
}

/// A partial solution of `A Dq + B q = Σ cⱼ Gⱼ`, with what is left of the
/// right side.
struct Member<E> {
    value: Polynomial<E>,
    left: Polynomial<E>,
    constants: Vec<F>,
}

/// `A Dq + B q = Σ cⱼ Gⱼ` in polynomials, for `q` of degree at most `bound`.
struct Cleared<'a, E> {
    axis: usize,
    a: &'a Polynomial<E>,
    b: &'a Polynomial<E>,
    bound: i64,
    /// The number of right sides; there may be no members left.
    count: usize,
}

impl<C: Scalars> Tower<'_, C> {
    /// A basis over ℚ(letters) of all `(y, c)` with
    /// `Dy + f y = Σ cⱼ rights[j]`, `y` in the tower of this height and `cⱼ`
    /// in ℚ(letters).
    pub(super) fn solutions(
        &self,
        height: usize,
        f: &C::Element,
        rights: &[C::Element],
    ) -> Outcome<Vec<Solution<C::Element>>> {
        let k = self.field;
        k.check()?;
        let Some(axis) = height.checked_sub(1) else {
            return self.constant_solutions(f, rights);
        };
        let (numerator, denominator) = k.fraction(f, axis)?;
        let rights = rights
            .iter()
            .map(|g| k.fraction(g, axis))
            .collect::<Result<Vec<_>, _>>()?;
        let d = self.solution_denominator(axis, [&numerator, &denominator], &rights)?;

        k.assume_nonzero(&numerator.leading_coefficient(k))?;
        for (a, _) in &rights {
            k.assume_nonzero(&a.leading_coefficient(k))?;
        }

        // y = q/d: Dq + (f − Dd/d) q = d Σ cⱼ gⱼ.
        let (rate, rate_denominator) = rational::lowest_terms(
            k,
            &p::subtract(
                k,
                &p::multiply(k, &numerator, &d)?,
                &p::multiply(k, &denominator, &self.derive_polynomial(axis, &d)?)?,
            )?,
            &p::multiply(k, &denominator, &d)?,
        )?;
        let rights = rights
            .iter()
            .map(|(a, e)| rational::lowest_terms(k, &p::multiply(k, a, &d)?, e))
            .collect::<Result<Vec<_>, _>>()?;
        k.assume_nonzero(&rate.leading_coefficient(k))?;
        let degree = rights
            .iter()
            .filter_map(|(a, e)| Some(a.degree()? as i64 - e.degree_or_zero() as i64))
            .max();
        let bound = self.degree_bound(axis, [&rate, &rate_denominator], degree)?;

        let mut a = rate_denominator.clone();
        for (_, e) in &rights {
            a = least_common_multiple(k, &a, e)?;
        }
        let clear = |n: &Polynomial<C::Element>, e: &Polynomial<C::Element>| {
            p::multiply(k, n, &p::divide_with_remainder(k, &a, e)?.0)
        };
        let b = clear(&rate, &rate_denominator)?;
        let count = rights.len();
        let (zero, one) = self.zero_and_one();
        let mut members = Vec::with_capacity(count);
        for (j, (n, e)) in rights.iter().enumerate() {
            let mut constants = vec![zero.clone(); count];
            constants[j] = one.clone();
            members.push(Member {
                value: Polynomial::zero(),
                left: clear(n, e)?,
                constants,
            });
        }
        let supplied = members
            .iter()
            .map(|m| m.left.degree_or_zero())
            .max()
            .unwrap_or(0) as i64;
        if bound > LARGEST_RESONANCE.max(supplied.saturating_add(1)) {
            return Err(Stop::Unsupported);
        }
        let equation = Cleared {
            axis,
            a: &a,
            b: &b,
            bound,
            count,
        };
        let members = if self.generators[axis].kind == Kind::Tangent {
            self.ascend(&equation, members)?
        } else {
            self.descend(&equation, members)?
        };
        let divisor = self.assemble(axis, &d)?;
        members
            .into_iter()
            .map(|m| {
                Ok(Solution {
                    value: k.divide(&self.assemble(axis, &m.value)?, &divisor)?,
                    constants: m.constants,
                })
            })
            .collect()
    }

    /// Height 0: `D = 0`, so the equation is linear algebra.
    fn constant_solutions(
        &self,
        f: &C::Element,
        rights: &[C::Element],
    ) -> Outcome<Vec<Solution<C::Element>>> {
        let k = self.field;
        let count = rights.len();
        let (zero, one) = self.zero_and_one();
        if !k.is_zero(f) {
            k.assume_nonzero(f)?;
            return rights
                .iter()
                .enumerate()
                .map(|(j, g)| {
                    let mut constants = vec![zero.clone(); count];
                    constants[j] = one.clone();
                    Ok(Solution {
                        value: k.divide(g, f)?,
                        constants,
                    })
                })
                .collect();
        }
        let vectors: Vec<_> = rights.iter().map(|g| vec![g.clone()]).collect();
        let mut found: Vec<_> = k
            .constant_relations(self.letters.first, &vectors)?
            .into_iter()
            .map(|constants| Solution {
                value: k.zero(),
                constants,
            })
            .collect();
        for value in k.constant_basis()? {
            found.push(Solution {
                value,
                constants: vec![zero.clone(); count],
            });
        }
        Ok(found)
    }

    /// As constants of a solution.
    fn zero_and_one(&self) -> (F, F) {
        let constants = self.field.real_field();
        (
            constants.rational_constant(&Rational::ZERO),
            constants.rational_constant(&Rational::ONE),
        )
    }

    /// The combinations of members in which the given vectors cancel.
    fn impose(
        &self,
        members: Vec<Member<C::Element>>,
        vectors: &[Vec<C::Element>],
    ) -> Outcome<Vec<Member<C::Element>>> {
        let k = self.field;
        if vectors.iter().all(|v| v.iter().all(|c| k.is_zero(c))) {
            return Ok(members);
        }
        let count = members.first().map_or(0, |m| m.constants.len());
        k.constant_relations(self.letters.first, vectors)?
            .iter()
            .map(|weights| self.combine(&members, weights, count))
            .collect()
    }

    fn combine(
        &self,
        members: &[Member<C::Element>],
        weights: &[F],
        count: usize,
    ) -> Outcome<Member<C::Element>> {
        let k = self.field;
        let constants = k.real_field();
        let (zero, _) = self.zero_and_one();
        let mut sum = Member {
            value: Polynomial::zero(),
            left: Polynomial::zero(),
            constants: vec![zero.clone(); count],
        };
        for (member, weight) in members.iter().zip(weights) {
            if weight.numerator.is_zero() {
                continue;
            }
            let scalar = k.embed_constant(weight);
            sum.value = p::add(k, &sum.value, &p::scale(k, &member.value, &scalar)?)?;
            sum.left = p::add(k, &sum.left, &p::scale(k, &member.left, &scalar)?)?;
            for (total, c) in sum.constants.iter_mut().zip(&member.constants) {
                *total = constants.add_multiple(total, c, weight)?;
            }
        }
        Ok(sum)
    }

    /// The members that solve the equation: nothing may be left.
    fn finished(&self, members: Vec<Member<C::Element>>) -> Outcome<Vec<Member<C::Element>>> {
        self.impose_coefficients(members, 0)
    }

    /// Require that what is left has no terms of this degree or higher.
    fn impose_coefficients(
        &self,
        members: Vec<Member<C::Element>>,
        lowest: usize,
    ) -> Outcome<Vec<Member<C::Element>>> {
        let k = self.field;
        let length = members
            .iter()
            .map(|m| m.left.coefficients().len())
            .max()
            .unwrap_or(0);
        let vectors: Vec<Vec<_>> = members
            .iter()
            .map(|m| (lowest..length).map(|i| m.left.coefficient(k, i)).collect())
            .collect();
        self.impose(members, &vectors)
    }

    /// A primitive or an exponential, from the highest power down. The image
    /// of `c tʲ` has degree at most `j + shift`. Either its coefficient there
    /// is `B`'s leading coefficient times `c`, or it is an equation for `c`
    /// one level down, whose whole solution space replaces the basis.
    fn descend(
        &self,
        equation: &Cleared<'_, C::Element>,
        members: Vec<Member<C::Element>>,
    ) -> Outcome<Vec<Member<C::Element>>> {
        let k = self.field;
        let &Cleared {
            axis, a, b, bound, ..
        } = equation;
        let Ok(bound) = usize::try_from(bound) else {
            return self.finished(members);
        };
        let shift = a.degree_or_zero().max(b.degree_or_zero());
        let mut members = self.impose_coefficients(members, bound + shift + 1)?;
        let generator = &self.generators[axis];
        let algebraic = b.degree_or_zero() > a.degree_or_zero();
        let lead = if algebraic { b } else { a }.leading_coefficient(k);
        k.assume_nonzero(&b.leading_coefficient(k))?;
        let rate = k.divide(&b.coefficient(k, shift), &lead)?;
        for j in (0..=bound).rev() {
            k.check()?;
            let rights = members
                .iter()
                .map(|m| k.divide(&m.left.coefficient(k, j + shift), &lead))
                .collect::<Result<Vec<_>, _>>()?;
            let found = if algebraic {
                rights
            } else {
                let rate = if generator.kind == Kind::Exponential {
                    k.add(&rate, &k.multiply(&generator.rate, &k.integer(j as i64)?)?)?
                } else {
                    rate.clone()
                };
                let found = self.solutions(axis, &rate, &rights)?;
                members = found
                    .iter()
                    .map(|s| self.combine(&members, &s.constants, equation.count))
                    .collect::<Outcome<Vec<_>>>()?;
                found.into_iter().map(|s| s.value).collect()
            };
            for (member, c) in members.iter_mut().zip(found) {
                let term = Polynomial::monomial(k, c, j);
                if term.is_zero() {
                    continue;
                }
                let image = p::add(
                    k,
                    &p::multiply(k, a, &self.derive_polynomial(axis, &term)?)?,
                    &p::multiply(k, b, &term)?,
                )?;
                member.left = p::subtract(k, &member.left, &image)?;
                member.value = p::add(k, &member.value, &term)?;
            }
            if members
                .iter()
                .any(|m| m.left.degree().is_some_and(|n| n >= j + shift))
            {
                return Err(crate::internal("a Risch equation left a solved degree").into());
            }
        }
        self.finished(members)
    }

    /// A tangent, from the lowest power of `s = t² + 1` up. With
    /// `D(sⁱ) = 2iη t sⁱ`, the coefficient `q = b t + a` of `sⁱ` satisfies
    /// `A (Dq + 2iη t q) + B q = left` modulo `s`, an equation over `K(ⅈ)`:
    /// the coupled system for `a` and `b`. If `s` divides `A` instead, `q`
    /// follows by division.
    fn ascend(
        &self,
        equation: &Cleared<'_, C::Element>,
        members: Vec<Member<C::Element>>,
    ) -> Outcome<Vec<Member<C::Element>>> {
        let k = self.field;
        let &Cleared {
            axis, a, b, bound, ..
        } = equation;
        let Ok(bound) = usize::try_from(bound) else {
            return self.finished(members);
        };
        let prime = self
            .special(axis)
            .ok_or_else(|| crate::internal("a tangent has a special prime"))?;
        let reduce = |poly: &Polynomial<C::Element>| {
            p::divide_with_remainder(k, poly, &prime).map(|(_, r)| r)
        };
        // Divide the equation by the power of s that its left side has.
        let (mut shared, _) = split_power(k, a, &prime)?;
        if !b.is_zero() {
            shared = shared.min(split_power(k, b, &prime)?.0);
        }
        let common = p::power(k, &prime, shared as u32)?;
        let a = p::divide_with_remainder(k, a, &common)?.0;
        let b = p::divide_with_remainder(k, b, &common)?.0;
        let mut vectors = Vec::with_capacity(members.len());
        for member in &members {
            let r = p::divide_with_remainder(k, &member.left, &common)?.1;
            vectors.push((0..2 * shared).map(|i| r.coefficient(k, i)).collect());
        }
        let mut members = self.impose(members, &vectors)?;
        for member in &mut members {
            member.left = p::divide_with_remainder(k, &member.left, &common)?.0;
        }

        let differential = !reduce(&a)?.is_zero();
        let (inverse, _) = p::half_extended_gcd(k, if differential { &a } else { &b }, &prime)?;
        let rate = reduce(&p::multiply(k, &b, &inverse)?)?;
        let double = k.multiply(&self.generators[axis].rate, &k.integer(2)?)?;
        let mut power = Polynomial::constant(k, k.one());
        for i in 0..=bound / 2 {
            k.check()?;
            let rights = members
                .iter()
                .map(|m| reduce(&p::multiply(k, &m.left, &inverse)?))
                .collect::<Result<Vec<_>, _>>()?;
            let motion = Polynomial::monomial(k, k.multiply(&double, &k.integer(i as i64)?)?, 1);
            let found = if differential {
                let rate = p::add(k, &rate, &motion)?;
                let found = C::solve_modulo_special(self, axis, &rate, &rights)?;
                members = found
                    .iter()
                    .map(|s| self.combine(&members, &s.constants, equation.count))
                    .collect::<Outcome<Vec<_>>>()?;
                found.into_iter().map(|s| s.value).collect()
            } else {
                rights
            };
            for (member, q) in members.iter_mut().zip(found) {
                let derivative = p::add(
                    k,
                    &self.derive_polynomial(axis, &q)?,
                    &p::multiply(k, &motion, &q)?,
                )?;
                let image = p::add(
                    k,
                    &p::multiply(k, &a, &derivative)?,
                    &p::multiply(k, &b, &q)?,
                )?;
                let (left, remainder) =
                    p::divide_with_remainder(k, &p::subtract(k, &member.left, &image)?, &prime)?;
                if !remainder.is_zero() {
                    return Err(crate::internal("a Risch equation left a solved order").into());
                }
                member.left = left;
                member.value = p::add(k, &member.value, &p::multiply(k, &q, &power)?)?;
            }
            power = p::multiply(k, &power, &prime)?;
        }
        self.finished(members)
    }
}

//! Poles and degrees that a solution of a Risch equation can have. Every
//! bound is from above: one that is too large only costs time, because the
//! equation itself decides.
use super::tower::split_power;
use super::*;

type Fraction<'a, E> = [&'a Polynomial<E>; 2];

impl<C: Scalars> Tower<'_, C> {
    /// A denominator of every solution of `Dy + f y = Σ cⱼ rights[j]`.
    pub(super) fn solution_denominator(
        &self,
        axis: usize,
        [a, d]: Fraction<'_, C::Element>,
        rights: &[Pair<C::Element>],
    ) -> Outcome<Polynomial<C::Element>> {
        let k = self.field;
        let special = self.special(axis);
        // The order at the special prime, and the other factors.
        let split = |e: &Polynomial<C::Element>| match &special {
            Some(prime) => split_power(k, e, prime),
            None => Ok((0, e.clone())),
        };
        let (order, d_normal) = split(d)?;
        let mut normal = Polynomial::constant(k, k.one());
        let mut highest = 0i64;
        for (_, e) in rights {
            let (n, e) = split(e)?;
            highest = highest.max(n as i64);
            // A pole of order m in y gives one of order at least m + 1,
            // and gcd(pⁿ, ∂(pⁿ)) is pⁿ⁻¹.
            let lower = p::gcd(k, &e, &p::derivative(k, &e)?)?;
            normal = least_common_multiple(k, &normal, &lower)?;
        }
        let resonant = self.normal_resonance(axis, a, d, &d_normal)?;
        normal = least_common_multiple(k, &normal, &resonant)?;

        let Some(prime) = special else {
            return Ok(normal);
        };
        if order > 0 {
            highest = (highest - order as i64).max(0);
        } else {
            // f is regular at the prime. Its value there, plus an integer
            // multiple of the motion of the prime, must be −Dz/z.
            let generator = &self.generators[axis];
            let found = if generator.kind == Kind::Tangent {
                let (inverse, _) = p::half_extended_gcd(k, d, &prime)?;
                let value = p::divide_with_remainder(k, &p::multiply(k, a, &inverse)?, &prime)?.1;
                let motion =
                    Polynomial::monomial(k, k.multiply(&generator.rate, &k.integer(2)?)?, 1);
                C::complex_combinations(self, axis, &[value, motion])?
            } else {
                let value = k.divide(&a.coefficient(k, 0), &d.coefficient(k, 0))?;
                self.combinations(axis, vec![value, generator.rate.clone()])?
            };
            if let Some(n) = self.resonance(&found)? {
                let order = n.saturating_neg();
                if order > LARGEST_RESONANCE.max(highest) {
                    return Err(Stop::Unsupported);
                }
                highest = highest.max(order);
            }
        }
        if highest > LARGEST_DEGREE as i64 {
            return Err(Stop::Unsupported);
        }
        Ok(p::multiply(
            k,
            &normal,
            &p::power(k, &prime, highest as u32)?,
        )?)
    }

    /// `Π pⁿ` over the simple normal poles `p` of `f = a/d` with residue a
    /// positive integer `n`: there the pole of `Dy` cancels that of `f y`.
    fn normal_resonance(
        &self,
        axis: usize,
        a: &Polynomial<C::Element>,
        d: &Polynomial<C::Element>,
        normal: &Polynomial<C::Element>,
    ) -> Outcome<Polynomial<C::Element>> {
        let k = self.field;
        let mut product = Polynomial::constant(k, k.one());
        let factors = p::square_free(k, normal)?;
        let Some(simple) = factors.first().filter(|f| f.degree_or_zero() > 0) else {
            return Ok(product);
        };
        if simple.degree_or_zero() > LARGEST_RESULTANT {
            return Err(Stop::Unsupported);
        }
        let cofactor = p::divide_with_remainder(k, d, simple)?.0;
        let motion = p::multiply(k, &cofactor, &self.derive_polynomial(axis, simple)?)?;
        let motion = p::divide_with_remainder(k, &motion, simple)?.1;
        let value = p::divide_with_remainder(k, a, simple)?.1;
        let residues = rational::logarithm::resultant_in_t(k, &value, simple, &motion)?;
        if residues.is_zero() {
            return Err(crate::internal("a fraction was not in lowest terms").into());
        }
        self.letters.keep(Use::NoInteger(
            residues
                .coefficients()
                .iter()
                .map(|c| k.components(c))
                .collect(),
        ));
        for n in k.integer_roots(&residues)? {
            if n <= 0 {
                continue;
            }
            let difference = p::subtract(k, &value, &p::scale(k, &motion, &k.integer(n)?)?)?;
            let prime = p::gcd(k, simple, &difference)?;
            if n == i64::MAX {
                // The residue could be any larger integer.
                return Err(Stop::Unsupported);
            }
            if prime.degree_or_zero() == 0 {
                continue;
            }
            if n > LARGEST_RESONANCE {
                return Err(Stop::Unsupported);
            }
            product = p::multiply(k, &product, &p::power(k, &prime, n as u32)?)?;
        }
        Ok(product)
    }

    /// The integer `n` for which `value + n · motion` can be a logarithmic
    /// derivative, from the relations between `[value, motion]`.
    fn resonance(&self, relations: &[Vec<Rational>]) -> Outcome<Option<i64>> {
        match relations {
            [] => Ok(None),
            [relation] => {
                let [value, motion] = relation.as_slice() else {
                    return Err(crate::internal("a relation has the wrong length").into());
                };
                if value.is_zero() {
                    // The motion alone contradicts admission.
                    return Err(Stop::Unsupported);
                }
                let run = self.field.ctx().run();
                let n = motion.divide(value, run).map_err(Error::from)?;
                if !n.is_integer() {
                    return Ok(None);
                }
                match n.numerator().to_i64() {
                    Some(n) => Ok(Some(n)),
                    None => Err(Stop::Unsupported),
                }
            }
            _ => Err(Stop::Unsupported),
        }
    }

    /// The degree of every polynomial solution of `Dq + f q = g`, with
    /// `f = r/e` and `degree` that of `g` at infinity (`None` for zero).
    /// Negative if there is none but zero.
    pub(super) fn degree_bound(
        &self,
        axis: usize,
        [r, e]: Fraction<'_, C::Element>,
        degree: Option<i64>,
    ) -> Outcome<i64> {
        let k = self.field;
        let supplied = degree.unwrap_or(-1);
        let growth = match r.degree() {
            Some(n) => n as i64 - e.degree_or_zero() as i64,
            None => i64::MIN,
        };
        let generator = &self.generators[axis];
        match generator.kind {
            // Dtᴺ grows by one degree.
            Kind::Tangent => {
                if growth > 1 {
                    return Ok(supplied - growth);
                }
                let mut bound = (supplied - 1).max(0);
                if growth == 1 {
                    let lead = k.divide(
                        &r.leading_coefficient(k),
                        &k.multiply(&e.leading_coefficient(k), &generator.rate)?,
                    )?;
                    match k.as_number(&lead) {
                        Some(n) if n.is_integer() => {
                            let n = n.negate().numerator().to_i64();
                            bound = bound.max(n.unwrap_or(i64::MAX));
                        }
                        Some(_) => {}
                        None => self.letters.keep(Use::NoInteger(vec![
                            k.components(&lead),
                            k.components(&k.one()),
                        ])),
                    }
                }
                Ok(bound)
            }
            _ if growth > 0 => Ok(supplied - growth),
            Kind::Exponential => {
                let value = if growth == 0 {
                    k.divide(&r.leading_coefficient(k), &e.leading_coefficient(k))?
                } else {
                    k.zero()
                };
                let found = self.combinations(axis, vec![value, generator.rate.clone()])?;
                let resonance = self.resonance(&found)?.unwrap_or(-1);
                Ok(supplied.max(resonance))
            }
            Kind::Primitive => {
                // f = f₀ + f₁/t + …: Dq loses a degree only if f₀ = −Dw/w,
                // and then the next coefficient asks for Dv = f₁ + N Dt.
                let (constant, rest) = p::divide_with_remainder(k, r, e)?;
                let constant = constant.coefficient(k, 0);
                if !k.is_zero(&constant) && self.solutions(axis, &constant, &[])?.is_empty() {
                    return Ok(supplied);
                }
                let first = match e.degree_or_zero().checked_sub(1) {
                    Some(n) => k.divide(&rest.coefficient(k, n), &e.leading_coefficient(k))?,
                    None => k.zero(),
                };
                let mut bound = (supplied + 1).max(0);
                let found = self.solutions(axis, &k.zero(), &[first, generator.rate.clone()])?;
                for solution in found {
                    let [value, motion] = solution.constants.as_slice() else {
                        return Err(crate::internal("a relation has the wrong length").into());
                    };
                    if value.numerator.is_zero() {
                        if !motion.numerator.is_zero() {
                            return Err(Stop::Unsupported);
                        }
                        continue;
                    }
                    let constants = k.real_field();
                    let n = constants.quotient(motion, value)?;
                    match constants.rational_value(&n) {
                        Some(n) if n.is_integer() => {
                            bound = bound.max(n.numerator().to_i64().unwrap_or(i64::MAX));
                        }
                        Some(_) => {}
                        None => self.letters.keep(Use::NoInteger(vec![
                            vec![n],
                            vec![constants.rational_constant(&Rational::ONE)],
                        ])),
                    }
                }
                Ok(bound)
            }
        }
    }
}

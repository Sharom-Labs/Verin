//! Generators, the derivation, and the canonical representation.
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Kind {
    /// `Dt = rate`: the variable itself, logarithms, and arctangents.
    Primitive,
    /// `Dt = rate · t`.
    Exponential,
    /// `Dt = rate · (t² + 1)`.
    Tangent,
}

#[derive(Clone, Debug)]
pub(super) struct Generator<E> {
    pub(super) kind: Kind,
    /// An element of the field of the generators before this one.
    pub(super) rate: E,
}

/// Generator `i` is variable `i` of the field. Generator 0 is the
/// integration variable, a primitive of rate 1 over the constants. The
/// tower of height `n` has the generators before `n`; height 0 is the
/// constants.
pub(super) struct Tower<'a, C: Scalars> {
    pub(super) field: &'a C,
    pub(super) generators: Vec<Generator<C::Element>>,
}

/// `f = polynomial + principal/sʳ + rest/normal`, with `s` the special
/// prime of the generator, `r = order`, and proper fractions.
pub(super) struct Parts<E> {
    pub(super) polynomial: Polynomial<E>,
    pub(super) order: usize,
    pub(super) principal: Polynomial<E>,
    pub(super) rest: Polynomial<E>,
    pub(super) normal: Polynomial<E>,
}

/// What Hermite reduction leaves: `f = D(exact) + polynomial +
/// principal/sʳ + proper/squarefree`.
pub(super) struct Reduced<E> {
    pub(super) exact: E,
    pub(super) polynomial: Polynomial<E>,
    pub(super) order: usize,
    pub(super) principal: Polynomial<E>,
    pub(super) proper: Polynomial<E>,
    pub(super) squarefree: Polynomial<E>,
}

pub(super) fn least_common_multiple<C: Field>(
    k: &C,
    a: &Polynomial<C::Element>,
    b: &Polynomial<C::Element>,
) -> Result<Polynomial<C::Element>, Error> {
    if a.degree_or_zero() == 0 {
        return Ok(b.clone());
    }
    let shared = p::gcd(k, a, b)?;
    p::multiply(k, a, &p::divide_with_remainder(k, b, &shared)?.0)
}

/// `poly` at an element, by Horner's rule.
pub(super) fn evaluate<C: Field>(
    k: &C,
    poly: &Polynomial<C::Element>,
    at: &C::Element,
) -> Result<C::Element, Error> {
    let mut value = k.zero();
    for c in poly.coefficients().iter().rev() {
        value = k.add(&k.multiply(&value, at)?, c)?;
    }
    Ok(value)
}

/// `(n, rest)` with `poly = primeⁿ rest` and `rest` not divisible; `poly`
/// nonzero and `prime` of positive degree.
pub(super) fn split_power<C: Field>(
    k: &C,
    poly: &Polynomial<C::Element>,
    prime: &Polynomial<C::Element>,
) -> Result<(usize, Polynomial<C::Element>), Error> {
    let mut rest = poly.clone();
    let mut n = 0;
    while !rest.is_zero() {
        let (quotient, remainder) = p::divide_with_remainder(k, &rest, prime)?;
        if !remainder.is_zero() {
            break;
        }
        rest = quotient;
        n += 1;
    }
    Ok((n, rest))
}

impl<C: Scalars> Tower<'_, C> {
    /// The only special prime of a generator: every other irreducible
    /// polynomial is coprime to its derivative in an admitted tower.
    pub(super) fn special(&self, axis: usize) -> Option<Polynomial<C::Element>> {
        let k = self.field;
        match self.generators[axis].kind {
            Kind::Primitive => None,
            Kind::Exponential => Some(Polynomial::monomial(k, k.one(), 1)),
            Kind::Tangent => Some(Polynomial::new(k, vec![k.one(), k.zero(), k.one()])),
        }
    }

    /// The derivative of the generator, as a polynomial in itself.
    pub(super) fn motion(&self, axis: usize) -> Result<Polynomial<C::Element>, Error> {
        let k = self.field;
        let rate = Polynomial::constant(k, self.generators[axis].rate.clone());
        match self.special(axis) {
            Some(special) => p::multiply(k, &rate, &special),
            None => Ok(rate),
        }
    }

    pub(super) fn derive(&self, f: &C::Element) -> Result<C::Element, Error> {
        let k = self.field;
        let mut sum = k.zero();
        for axis in 0..self.generators.len() {
            let partial = k.partial(f, axis)?;
            if !k.is_zero(&partial) {
                let motion = self.assemble(axis, &self.motion(axis)?)?;
                sum = k.add(&sum, &k.multiply(&partial, &motion)?)?;
            }
        }
        Ok(sum)
    }

    /// The derivation on polynomials in one generator.
    pub(super) fn derive_polynomial(
        &self,
        axis: usize,
        poly: &Polynomial<C::Element>,
    ) -> Result<Polynomial<C::Element>, Error> {
        let k = self.field;
        let coefficients = p::map(k, k, poly, |c| self.derive(c))?;
        let inner = p::multiply(k, &self.motion(axis)?, &p::derivative(k, poly)?)?;
        p::add(k, &coefficients, &inner)
    }

    /// A polynomial in a generator as an element of the field.
    pub(super) fn assemble(
        &self,
        axis: usize,
        poly: &Polynomial<C::Element>,
    ) -> Result<C::Element, Error> {
        evaluate(self.field, poly, &self.field.variable(axis)?)
    }

    pub(super) fn quotient(
        &self,
        axis: usize,
        numerator: &Polynomial<C::Element>,
        denominator: &Polynomial<C::Element>,
    ) -> Result<C::Element, Error> {
        self.field.divide(
            &self.assemble(axis, numerator)?,
            &self.assemble(axis, denominator)?,
        )
    }

    pub(super) fn parts(&self, axis: usize, f: &C::Element) -> Result<Parts<C::Element>, Error> {
        let k = self.field;
        let (numerator, denominator) = k.fraction(f, axis)?;
        let (polynomial, remainder) = p::divide_with_remainder(k, &numerator, &denominator)?;
        let (order, normal, special) = match self.special(axis) {
            Some(prime) => {
                let (order, normal) = split_power(k, &denominator, &prime)?;
                (order, normal, p::power(k, &prime, order as u32)?)
            }
            None => (0, denominator, Polynomial::constant(k, k.one())),
        };
        if order == 0 {
            return Ok(Parts {
                polynomial,
                order,
                principal: Polynomial::zero(),
                rest: remainder,
                normal,
            });
        }
        // remainder = principal · normal + rest · special.
        let (inverse, _) = p::half_extended_gcd(k, &normal, &special)?;
        let principal =
            p::divide_with_remainder(k, &p::multiply(k, &remainder, &inverse)?, &special)?.1;
        let rest = p::divide_with_remainder(
            k,
            &p::subtract(k, &remainder, &p::multiply(k, &principal, &normal)?)?,
            &special,
        )?
        .0;
        Ok(Parts {
            polynomial,
            order,
            principal,
            rest,
            normal,
        })
    }

    pub(super) fn reduce(&self, axis: usize, f: &C::Element) -> Result<Reduced<C::Element>, Error> {
        let k = self.field;
        let parts = self.parts(axis, f)?;
        let reduced = rational::hermite::differential(k, &parts.rest, &parts.normal, |poly| {
            self.derive_polynomial(axis, poly)
        })?;
        let (extra, proper) = p::divide_with_remainder(k, &reduced.remaining, &reduced.squarefree)?;
        Ok(Reduced {
            exact: self.quotient(axis, &reduced.numerator, &reduced.denominator)?,
            polynomial: p::add(k, &parts.polynomial, &extra)?,
            order: parts.order,
            principal: parts.principal,
            proper,
            squarefree: reduced.squarefree,
        })
    }

    /// A basis of the rational `λ` for which `Σ λᵢ values[i]` can be a
    /// logarithmic derivative of the tower of this height, or a rational
    /// multiple of one. The conditions are necessary: such a derivative has
    /// no Hermite part, is bounded at the special places and at infinity,
    /// and has there a value of the same kind one level down, plus an
    /// integer multiple of the rate of an exponential. Over the constants
    /// it is 0. For a derivative `Du` they are also sufficient, so the rates
    /// of an admitted tower stay independent.
    pub(super) fn combinations(
        &self,
        height: usize,
        mut values: Vec<C::Element>,
    ) -> Outcome<Vec<Vec<Rational>>> {
        let k = self.field;
        let count = values.len();
        if self.generators[..height]
            .iter()
            .any(|g| g.kind == Kind::Tangent)
        {
            let values: Vec<_> = values
                .into_iter()
                .map(|v| Polynomial::constant(k, v))
                .collect();
            return C::complex_combinations(self, height, &values);
        }
        let mut conditions = vec![Vec::new(); count];
        for axis in (0..height).rev() {
            k.check()?;
            for (value, row) in values.iter_mut().zip(&mut conditions) {
                let reduced = self.reduce(axis, value)?;
                let constant = reduced.polynomial.coefficient(k, 0);
                let growing = p::subtract(
                    k,
                    &reduced.polynomial,
                    &Polynomial::constant(k, constant.clone()),
                )?;
                row.push(self.assemble(axis, &growing)?);
                row.push(reduced.exact);
                if let Some(prime) = self.special(axis) {
                    let special = p::power(k, &prime, reduced.order as u32)?;
                    row.push(self.quotient(axis, &reduced.principal, &special)?);
                }
                *value = constant;
            }
            let generator = &self.generators[axis];
            if generator.kind == Kind::Exponential {
                values.push(generator.rate.clone());
                let length = conditions.first().map_or(0, Vec::len);
                conditions.push(vec![k.zero(); length]);
            }
        }
        for (value, row) in values.into_iter().zip(&mut conditions) {
            row.push(value);
        }
        let mut found = k.relations(&conditions)?;
        for relation in &mut found {
            relation.truncate(count);
        }
        // A relation among the rates of the tower alone would contradict
        // its admission.
        if found.iter().any(|r| r.iter().all(Rational::is_zero)) {
            return Err(Stop::Unsupported);
        }
        Ok(found)
    }
}

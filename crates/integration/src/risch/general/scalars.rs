//! What the algorithms need of a coefficient field. There are two: `K`, the
//! rational functions of the variable and the generators over ℚ, and
//! `K(ⅈ)`. All generators are variables of one field, so an element of a
//! lower field is the same data in every field above it.
use super::*;
use crate::field::ExtensionField;
use verin_polynomials::{Monomial, MultivariateIntegerPolynomial as Multi};

/// `K(ⅈ)`, with elements `a + b ⅈ` as polynomials of degree below 2.
pub(super) type Complex<'b, 'c, 'w> = ExtensionField<'b, K<'c, 'w>>;

pub(super) trait Scalars: Field + Sized {
    fn number(&self, value: &Rational) -> Self::Element;
    /// The rational value of a rational constant.
    fn as_number(&self, a: &Self::Element) -> Option<Rational>;
    /// The variable of a generator; 0 is the integration variable.
    fn variable(&self, axis: usize) -> Result<Self::Element, Error>;
    /// The formal partial derivative.
    fn partial(&self, a: &Self::Element, axis: usize) -> Result<Self::Element, Error>;
    /// Numerator and monic denominator in one variable, in lowest terms.
    fn fraction(&self, a: &Self::Element, axis: usize) -> Result<Pair<Self::Element>, Error>;
    /// The constants ℚ or ℚ(ⅈ), as a vector space over ℚ.
    fn constant_basis(&self) -> Result<Vec<Self::Element>, Error>;
    fn relations(&self, vectors: &[Vec<Self::Element>]) -> Result<Vec<Vec<Rational>>, Error>;
    /// Integers that contain the integer roots of a nonzero polynomial.
    fn integer_roots(&self, r: &Polynomial<Self::Element>) -> Result<Vec<i64>, Error>;
    /// The parametric Risch equation over the residue field `K(ⅈ)` of the
    /// special prime `t² + 1` of a tangent. An element `b t + a` stands for
    /// `a + b ⅈ`.
    fn solve_modulo_special(
        tower: &Tower<'_, Self>,
        height: usize,
        rate: &Polynomial<Self::Element>,
        rights: &[Polynomial<Self::Element>],
    ) -> Outcome<Vec<Solution<Polynomial<Self::Element>>>>;
    /// [`Tower::combinations`] over `K(ⅈ)`, for values given as above.
    fn complex_combinations(
        tower: &Tower<'_, Self>,
        height: usize,
        values: &[Polynomial<Self::Element>],
    ) -> Outcome<Vec<Vec<Rational>>>;
}

/// The coefficients of an integer polynomial in one of its variables.
fn coefficients(k: &K<'_, '_>, poly: &Multi, axis: usize) -> Result<P, Error> {
    let mut groups = Vec::<Vec<_>>::new();
    for (monomial, c) in poly.terms() {
        let mut exponents = monomial.exponents().to_vec();
        let power = std::mem::take(&mut exponents[axis]) as usize;
        if power >= LARGEST_DEGREE {
            return Err(crate::polynomial_error(
                verin_polynomials::PolynomialError::Undecided,
            ));
        }
        if groups.len() <= power {
            groups.resize_with(power + 1, Vec::new);
        }
        groups[power].push((Monomial::new(exponents), c.clone()));
    }
    let one = k.one().denominator;
    let cs = groups
        .into_iter()
        .map(|terms| {
            let numerator =
                Multi::new(k.count, poly.order(), terms).map_err(crate::polynomial_error)?;
            k.polynomial_fraction(numerator, one.clone())
        })
        .collect::<Result<Vec<_>, Error>>()?;
    Ok(P::new(k, cs))
}

impl Scalars for K<'_, '_> {
    fn number(&self, value: &Rational) -> F {
        self.rational(value)
    }

    fn as_number(&self, a: &F) -> Option<Rational> {
        self.as_rational(a)
    }

    fn variable(&self, axis: usize) -> Result<F, Error> {
        self.parameter(axis)
    }

    fn partial(&self, a: &F, axis: usize) -> Result<F, Error> {
        base::partial(self, a, axis)
    }

    /// A reduced fraction stays reduced as a fraction in one variable over
    /// the field of the others (Gauss), so no gcd is needed.
    fn fraction(&self, a: &F, axis: usize) -> Result<Pair<F>, Error> {
        if a.numerator.is_zero() {
            return Ok((P::zero(), P::constant(self, self.one())));
        }
        let numerator = coefficients(self, &a.numerator, axis)?;
        let denominator = coefficients(self, &a.denominator, axis)?;
        let lead = denominator.leading_coefficient(self);
        if self.is_one(&lead) {
            return Ok((numerator, denominator));
        }
        let inverse = self.inverse(&lead)?;
        Ok((
            p::scale(self, &numerator, &inverse)?,
            p::scale(self, &denominator, &inverse)?,
        ))
    }

    fn constant_basis(&self) -> Result<Vec<F>, Error> {
        Ok(vec![self.one()])
    }

    fn relations(&self, vectors: &[Vec<F>]) -> Result<Vec<Vec<Rational>>, Error> {
        linear::relations(self, vectors)
    }

    fn integer_roots(&self, r: &P) -> Result<Vec<i64>, Error> {
        let coefficients: Vec<_> = r.coefficients().iter().map(|c| vec![c.clone()]).collect();
        linear::integer_roots(self, &coefficients)
    }

    fn solve_modulo_special(
        tower: &Tower<'_, Self>,
        height: usize,
        rate: &P,
        rights: &[P],
    ) -> Outcome<Vec<Solution<P>>> {
        let complex = imaginary_extension(tower.field)?;
        let change = Change::new(&complex, &tower.generators[..height]);
        let upper = change.tower(&tower.generators[..height])?;
        let rate = change.to_exponentials(rate)?;
        let rights = rights
            .iter()
            .map(|f| change.to_exponentials(f))
            .collect::<Result<Vec<_>, _>>()?;
        upper
            .solutions(height, &rate, &rights)?
            .into_iter()
            .map(|s| {
                Ok(Solution {
                    value: change.to_tangents(&s.value)?,
                    constants: s.constants,
                })
            })
            .collect()
    }

    fn complex_combinations(
        tower: &Tower<'_, Self>,
        height: usize,
        values: &[P],
    ) -> Outcome<Vec<Vec<Rational>>> {
        let complex = imaginary_extension(tower.field)?;
        let change = Change::new(&complex, &tower.generators[..height]);
        let upper = change.tower(&tower.generators[..height])?;
        let values = values
            .iter()
            .map(|f| change.to_exponentials(f))
            .collect::<Result<Vec<_>, _>>()?;
        upper.combinations(height, values)
    }
}

impl Scalars for Complex<'_, '_, '_> {
    fn number(&self, value: &Rational) -> P {
        self.embed(&self.base.rational(value))
    }

    fn as_number(&self, a: &P) -> Option<Rational> {
        if a.degree_or_zero() > 0 {
            return None;
        }
        self.base.as_rational(&a.coefficient(self.base, 0))
    }

    fn variable(&self, axis: usize) -> Result<P, Error> {
        Ok(self.embed(&self.base.parameter(axis)?))
    }

    fn partial(&self, a: &P, axis: usize) -> Result<P, Error> {
        p::map(self.base, self.base, a, |c| {
            base::partial(self.base, c, axis)
        })
    }

    /// Put both components over their common denominator. Real and imaginary
    /// numerators can share a complex factor with it, so this needs a gcd.
    fn fraction(&self, a: &P, axis: usize) -> Result<Pair<P>, Error> {
        let k = self.base;
        let embed = |poly: &P| p::map(k, self, poly, |c| Ok(self.embed(c)));
        let (real, d) = k.fraction(&a.coefficient(k, 0), axis)?;
        let imaginary = a.coefficient(k, 1);
        if k.is_zero(&imaginary) {
            return Ok((embed(&real)?, embed(&d)?));
        }
        let (imaginary, e) = k.fraction(&imaginary, axis)?;
        let common = least_common_multiple(k, &d, &e)?;
        let cleared = |a: &P, d: &P| -> Result<P, Error> {
            p::multiply(k, a, &p::divide_with_remainder(k, &common, d)?.0)
        };
        let real = embed(&cleared(&real, &d)?)?;
        let imaginary = embed(&cleared(&imaginary, &e)?)?;
        let numerator = p::add(
            self,
            &real,
            &p::scale(self, &imaginary, &self.generator()?)?,
        )?;
        rational::lowest_terms(self, &numerator, &embed(&common)?)
    }

    fn constant_basis(&self) -> Result<Vec<P>, Error> {
        Ok(vec![self.one(), self.generator()?])
    }

    fn relations(&self, vectors: &[Vec<P>]) -> Result<Vec<Vec<Rational>>, Error> {
        let vectors: Vec<Vec<F>> = vectors
            .iter()
            .map(|v| v.iter().flat_map(|a| self.components(a)).collect())
            .collect();
        linear::relations(self.base, &vectors)
    }

    fn integer_roots(&self, r: &Polynomial<P>) -> Result<Vec<i64>, Error> {
        let coefficients: Vec<_> = r
            .coefficients()
            .iter()
            .map(|c| self.components(c).to_vec())
            .collect();
        linear::integer_roots(self.base, &coefficients)
    }

    fn solve_modulo_special(
        _: &Tower<'_, Self>,
        _: usize,
        _: &Polynomial<P>,
        _: &[Polynomial<P>],
    ) -> Outcome<Vec<Solution<Polynomial<P>>>> {
        Err(crate::internal("a tangent was left over the complex constants").into())
    }

    fn complex_combinations(
        _: &Tower<'_, Self>,
        _: usize,
        _: &[Polynomial<P>],
    ) -> Outcome<Vec<Vec<Rational>>> {
        Err(crate::internal("a tangent was left over the complex constants").into())
    }
}

impl Complex<'_, '_, '_> {
    fn components(&self, a: &P) -> [F; 2] {
        [a.coefficient(self.base, 0), a.coefficient(self.base, 1)]
    }
}

pub(super) fn imaginary_extension<'b, 'c, 'w>(
    k: &'b K<'c, 'w>,
) -> Result<Complex<'b, 'c, 'w>, Error> {
    ExtensionField::new(k, &P::new(k, vec![k.one(), k.zero(), k.one()]))
}

/// Over `K(ⅈ)` a tangent `t` is replaced by `τ = (t − ⅈ)/(t + ⅈ)`. With
/// `Dt = η (t² + 1)` this gives `Dτ = 2ⅈη τ`, an exponential. The same
/// variable of the field stands for `t` before the change and `τ` after it.
struct Change<'a, 'b, 'c, 'w> {
    complex: &'a Complex<'b, 'c, 'w>,
    tangents: Vec<usize>,
}

impl<'a, 'b, 'c, 'w> Change<'a, 'b, 'c, 'w> {
    fn new(complex: &'a Complex<'b, 'c, 'w>, generators: &[Generator<F>]) -> Self {
        let tangents = generators
            .iter()
            .enumerate()
            .filter(|(_, g)| g.kind == Kind::Tangent)
            .map(|(axis, _)| axis)
            .collect();
        Change { complex, tangents }
    }

    fn tower(&self, generators: &[Generator<F>]) -> Result<Tower<'a, Complex<'b, 'c, 'w>>, Error> {
        let c = self.complex;
        let generators = generators
            .iter()
            .map(|g| {
                let rate = self.to_exponentials(&c.embed(&g.rate))?;
                Ok(match g.kind {
                    Kind::Tangent => Generator {
                        kind: Kind::Exponential,
                        rate: c.multiply(&rate, &c.multiply(&c.integer(2)?, &c.generator()?)?)?,
                    },
                    kind => Generator { kind, rate },
                })
            })
            .collect::<Result<Vec<_>, Error>>()?;
        Ok(Tower {
            field: c,
            generators,
        })
    }

    /// `t = ⅈ (1 + τ)/(1 − τ)`.
    fn to_exponentials(&self, a: &P) -> Result<P, Error> {
        let c = self.complex;
        self.replace(a, |v| {
            c.divide(
                &c.multiply(&c.generator()?, &c.add(&c.one(), v)?)?,
                &c.subtract(&c.one(), v)?,
            )
        })
    }

    /// `τ = (t − ⅈ)/(t + ⅈ)`.
    fn to_tangents(&self, a: &P) -> Result<P, Error> {
        let c = self.complex;
        let i = c.generator()?;
        self.replace(a, |v| c.divide(&c.subtract(v, &i)?, &c.add(v, &i)?))
    }

    fn replace(&self, a: &P, value: impl Fn(&P) -> Result<P, Error>) -> Result<P, Error> {
        let c = self.complex;
        let mut a = a.clone();
        for &axis in &self.tangents {
            let (numerator, denominator) = c.fraction(&a, axis)?;
            if numerator.degree_or_zero() == 0 && denominator.degree_or_zero() == 0 {
                continue;
            }
            let at = value(&c.variable(axis)?)?;
            a = c.divide(
                &evaluate(c, &numerator, &at)?,
                &evaluate(c, &denominator, &at)?,
            )?;
        }
        Ok(a)
    }
}

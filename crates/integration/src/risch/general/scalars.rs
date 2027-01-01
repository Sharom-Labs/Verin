//! What the algorithms need of a coefficient field. There are two: `K`, the
//! rational functions of the variable and the generators over ℚ, and
//! `K(ⅈ)`. All generators are variables of one field, so an element of a
//! lower field is the same data in every field above it.
use super::*;
use crate::field::ExtensionField;
use verin_polynomials::Monomial;

/// `K(ⅈ)`, with elements `a + b ⅈ` as polynomials of degree below 2.
pub(super) type Complex<'b, 'c, 'w> = ExtensionField<'b, K<'c, 'w>>;

pub(super) trait Scalars: Field + Sized {
    /// The rational value of a rational constant.
    fn as_number(&self, a: &Self::Element) -> Option<Rational>;
    /// The variable of a generator; 0 is the integration variable.
    fn variable(&self, axis: usize) -> Result<Self::Element, Error>;
    /// The formal partial derivative.
    fn partial(&self, a: &Self::Element, axis: usize) -> Result<Self::Element, Error>;
    /// Numerator and monic denominator in one variable, in lowest terms.
    fn fraction(&self, a: &Self::Element, axis: usize) -> Result<Pair<Self::Element>, Error>;
    /// A constant of `K`, an element of ℚ(letters).
    fn embed_constant(&self, c: &F) -> Self::Element;
    /// The field `K`, in which the constants ℚ(letters) lie.
    fn real_field(&self) -> &dyn ConstantArithmetic;
    /// The parts of an element in `K`: one, or its real and imaginary parts.
    fn components(&self, a: &Self::Element) -> Vec<F>;
    /// Record that an element is not zero, if there are letters.
    fn assume_nonzero(&self, a: &Self::Element) -> Result<(), Error>;
    /// The distinct monic irreducible factors of a squarefree polynomial.
    fn normal_factors(
        &self,
        d: &Polynomial<Self::Element>,
    ) -> Result<Vec<Polynomial<Self::Element>>, Error>;
    /// A basis over ℚ(letters) of the relations between the vectors.
    fn constant_relations(
        &self,
        first_letter: usize,
        vectors: &[Vec<Self::Element>],
    ) -> Result<Vec<Vec<F>>, Error>;
    /// The constants ℚ(letters) or ℚ(ⅈ, letters), as a vector space over
    /// ℚ(letters).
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

/// What the constants of a solution need. An object, so that an algorithm
/// over `K` or `K(ⅈ)` need not name the lifetimes of `K`.
pub(super) trait ConstantArithmetic {
    /// `total + c · weight`.
    fn add_multiple(&self, total: &F, c: &F, weight: &F) -> Result<F, Error>;
    fn quotient(&self, a: &F, b: &F) -> Result<F, Error>;
    fn rational_constant(&self, value: &Rational) -> F;
    fn rational_value(&self, a: &F) -> Option<Rational>;
}

impl ConstantArithmetic for K<'_, '_> {
    fn add_multiple(&self, total: &F, c: &F, weight: &F) -> Result<F, Error> {
        self.add(total, &self.multiply(c, weight)?)
    }

    fn quotient(&self, a: &F, b: &F) -> Result<F, Error> {
        self.divide(a, b)
    }

    fn rational_constant(&self, value: &Rational) -> F {
        self.rational(value)
    }

    fn rational_value(&self, a: &F) -> Option<Rational> {
        self.as_rational(a)
    }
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

    fn embed_constant(&self, c: &F) -> F {
        c.clone()
    }

    fn real_field(&self) -> &dyn ConstantArithmetic {
        self
    }

    fn components(&self, a: &F) -> Vec<F> {
        vec![a.clone()]
    }

    fn assume_nonzero(&self, a: &F) -> Result<(), Error> {
        self.record(&a.numerator);
        Ok(())
    }

    fn normal_factors(&self, d: &P) -> Result<Vec<P>, Error> {
        self.factor_over_integers(d)
    }

    fn constant_relations(
        &self,
        first_letter: usize,
        vectors: &[Vec<F>],
    ) -> Result<Vec<Vec<F>>, Error> {
        linear::constant_relations(self, first_letter, vectors)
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
        let change = Change::new(&complex, &tower.generators[..height], tower.letters);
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
        let change = Change::new(&complex, &tower.generators[..height], tower.letters);
        let upper = change.tower(&tower.generators[..height])?;
        let values = values
            .iter()
            .map(|f| change.to_exponentials(f))
            .collect::<Result<Vec<_>, _>>()?;
        upper.combinations(height, values)
    }
}

impl Scalars for Complex<'_, '_, '_> {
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

    fn embed_constant(&self, c: &F) -> P {
        self.embed(c)
    }

    fn real_field(&self) -> &dyn ConstantArithmetic {
        self.base
    }

    fn components(&self, a: &P) -> Vec<F> {
        vec![a.coefficient(self.base, 0), a.coefficient(self.base, 1)]
    }

    /// The norm is the condition: at complex values of the letters
    /// `a + b ⅈ` can vanish when `a` and `b` don't.
    fn assume_nonzero(&self, a: &P) -> Result<(), Error> {
        if self.base.recording.get() && !a.is_zero() {
            self.inverse(a)?;
        }
        Ok(())
    }

    /// Trager, *Algebraic factoring and rational function integration*
    /// (1976): a shift `d(t − s ⅈ)` with a squarefree norm has one factor for
    /// each factor of the norm over `K`. At most `n²` shifts fail.
    fn normal_factors(&self, d: &Polynomial<P>) -> Result<Vec<Polynomial<P>>, Error> {
        let k = self.base;
        let n = d.degree_or_zero() as i64;
        for s in 0..=n * n {
            self.check()?;
            let step = self.multiply(&self.integer(s)?, &self.generator()?)?;
            let shifted = shift(self, d, &self.negate(&step)?)?;
            let conjugate = p::map(self, self, &shifted, |c| {
                Ok(P::new(
                    k,
                    vec![c.coefficient(k, 0), k.negate(&c.coefficient(k, 1))?],
                ))
            })?;
            let norm = p::multiply(self, &shifted, &conjugate)?;
            let norm = p::map(self, k, &norm, |c| Ok(c.coefficient(k, 0)))?;
            if p::gcd(k, &norm, &p::derivative(k, &norm)?)?.degree_or_zero() > 0 {
                continue;
            }
            let mut factors = Vec::new();
            for real in k.factor_over_integers(&norm)? {
                let real = p::map(k, self, &real, |c| Ok(self.embed(c)))?;
                let factor = p::gcd(self, &shifted, &real)?;
                if factor.degree_or_zero() == 0 {
                    return Err(crate::internal("a factor of a norm gave no factor"));
                }
                factors.push(p::monic(self, &shift(self, &factor, &step)?)?);
            }
            return Ok(factors);
        }
        Err(crate::internal("no shift has a squarefree norm"))
    }

    fn constant_relations(
        &self,
        first_letter: usize,
        vectors: &[Vec<P>],
    ) -> Result<Vec<Vec<F>>, Error> {
        linear::constant_relations(self.base, first_letter, &self.split(vectors))
    }

    fn constant_basis(&self) -> Result<Vec<P>, Error> {
        Ok(vec![self.one(), self.generator()?])
    }

    fn relations(&self, vectors: &[Vec<P>]) -> Result<Vec<Vec<Rational>>, Error> {
        linear::relations(self.base, &self.split(vectors))
    }

    fn integer_roots(&self, r: &Polynomial<P>) -> Result<Vec<i64>, Error> {
        let coefficients: Vec<_> = r
            .coefficients()
            .iter()
            .map(|c| self.components(c))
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
    fn split(&self, vectors: &[Vec<P>]) -> Vec<Vec<F>> {
        vectors
            .iter()
            .map(|v| v.iter().flat_map(|a| self.components(a)).collect())
            .collect()
    }
}

/// `poly(t + by)`, by Horner's rule.
fn shift<C: Field>(
    k: &C,
    poly: &Polynomial<C::Element>,
    by: &C::Element,
) -> Result<Polynomial<C::Element>, Error> {
    let linear = Polynomial::new(k, vec![by.clone(), k.one()]);
    let mut value = Polynomial::zero();
    for c in poly.coefficients().iter().rev() {
        value = p::add(
            k,
            &p::multiply(k, &value, &linear)?,
            &Polynomial::constant(k, c.clone()),
        )?;
    }
    Ok(value)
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
    letters: &'a Letters,
    tangents: Vec<usize>,
}

impl<'a, 'b, 'c, 'w> Change<'a, 'b, 'c, 'w> {
    fn new(
        complex: &'a Complex<'b, 'c, 'w>,
        generators: &[Generator<F>],
        letters: &'a Letters,
    ) -> Self {
        let tangents = generators
            .iter()
            .enumerate()
            .filter(|(_, g)| g.kind == Kind::Tangent)
            .map(|(axis, _)| axis)
            .collect();
        Change {
            complex,
            letters,
            tangents,
        }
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
                        argument: None,
                    },
                    kind => Generator {
                        kind,
                        rate,
                        argument: None,
                    },
                })
            })
            .collect::<Result<Vec<_>, Error>>()?;
        Ok(Tower {
            field: c,
            generators,
            letters: self.letters,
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

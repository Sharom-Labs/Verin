//! Sequences that are sums of hypergeometric terms, with exact values.
//!
//! A [`Term`] is `Σ u(n, t) · Π_{j=m}^{n-1} t a(j)/b(j)`, the sum over the
//! roots `t` of an irreducible polynomial over the constants. With
//! `a = b = 1` and `u` a polynomial in `n`, this is `n^j tⁿ` of a recurrence
//! with constant coefficients; `t = 1`, `a = n + 1` is a factorial. The sum
//! over all roots keeps every value in the field of constants.

use verin_kernel::Error;

use crate::field::{ConstantField, ExtensionField, Field, Fraction, FunctionField, integer_roots};
use crate::polynomial::{self, Polynomial};
use crate::shift::integer_roots_in_extension;

/// A rational function of the index over an extension `K(t)`.
pub type Multiplier<E> = Fraction<Polynomial<E>>;

#[derive(Clone, Debug, PartialEq)]
pub struct Term<E> {
    /// Monic and irreducible, not `t`.
    pub modulus: Polynomial<E>,
    /// `a`, monic.
    pub numerator: Polynomial<E>,
    /// `b`, monic.
    pub denominator: Polynomial<E>,
    /// `u`.
    pub multiplier: Multiplier<E>,
}

/// A sum of terms, each product starting at `from`; it gives the values for
/// `n ≥ from`, where no `a` or `b` vanishes and no `u` has a pole.
#[derive(Clone, Debug, PartialEq)]
pub struct Sequence<E> {
    pub from: i64,
    pub terms: Vec<Term<E>>,
}

impl<E: Clone + PartialEq + std::fmt::Debug> Term<E> {
    /// `value · t₀ⁿ`-like term with a scale in the constants.
    pub fn new<K: ConstantField<Element = E>>(
        k: &K,
        scale: &E,
        numerator: Polynomial<E>,
        denominator: Polynomial<E>,
        multiplier: &Fraction<E>,
    ) -> Result<Self, Error> {
        let modulus = Polynomial::new(k, vec![k.negate(scale)?, k.one()]);
        let extension = ExtensionField::new(k, &modulus)?;
        Ok(Term {
            multiplier: Fraction {
                numerator: lift(k, &extension, &multiplier.numerator)?,
                denominator: lift(k, &extension, &multiplier.denominator)?,
            },
            modulus,
            numerator,
            denominator,
        })
    }

    /// A rational function of the index.
    pub fn rational<K: ConstantField<Element = E>>(
        k: &K,
        value: &Fraction<E>,
    ) -> Result<Self, Error> {
        let one = Polynomial::constant(k, k.one());
        Self::new(k, &k.one(), one.clone(), one, value)
    }

    /// `t a(n)/b(n)`, the quotient of consecutive products.
    pub fn ratio<K: ConstantField<Element = E>>(
        &self,
        functions: &FunctionField<'_, ExtensionField<'_, K>>,
    ) -> Result<Multiplier<E>, Error> {
        let extension = functions.constants;
        let k = extension.base;
        let quotient = functions.fraction(
            &lift(k, extension, &self.numerator)?,
            &lift(k, extension, &self.denominator)?,
        )?;
        functions.scale(&quotient, &extension.generator()?)
    }

    /// The integers where a product or the multiplier is not defined, or
    /// where the product becomes zero.
    pub fn singular_indices<K: ConstantField<Element = E>>(
        &self,
        k: &K,
    ) -> Result<Vec<i64>, Error> {
        let extension = ExtensionField::new(k, &self.modulus)?;
        let mut found = integer_roots(k, &self.numerator)?;
        found.extend(integer_roots(k, &self.denominator)?);
        found.extend(integer_roots_in_extension(
            &extension,
            &self.multiplier.denominator,
        )?);
        found.sort_unstable();
        found.dedup();
        Ok(found)
    }

    /// The values at `from, from + 1, …`, `count` of them.
    fn values<K: ConstantField<Element = E>>(
        &self,
        k: &K,
        from: i64,
        count: usize,
    ) -> Result<Vec<E>, Error> {
        let extension = ExtensionField::new(k, &self.modulus)?;
        let functions = FunctionField::new(&extension);
        let ratio = self.ratio(&functions)?;
        let mut product = extension.one();
        let mut found = Vec::with_capacity(count);
        for step in 0..count {
            k.check()?;
            let at = from
                .checked_add(step as i64)
                .ok_or_else(|| crate::internal("an index is too large"))?;
            let multiplier = value_at(&functions, &self.multiplier, at)?;
            let value = extension.multiply(&multiplier, &product)?;
            found.push(extension.trace(&value)?);
            if step + 1 < count {
                product = extension.multiply(&product, &value_at(&functions, &ratio, at)?)?;
            }
        }
        Ok(found)
    }
}

impl<E: Clone + PartialEq + std::fmt::Debug> Sequence<E> {
    /// The values at `from, from + 1, …`, `count` of them.
    pub fn values<K: ConstantField<Element = E>>(
        &self,
        k: &K,
        count: usize,
    ) -> Result<Vec<E>, Error> {
        let mut sum = vec![k.zero(); count];
        for term in &self.terms {
            for (total, value) in sum.iter_mut().zip(term.values(k, self.from, count)?) {
                *total = k.add(total, &value)?;
            }
        }
        Ok(sum)
    }

    /// The same sequence with products that start at a later index.
    pub fn starting_at<K: ConstantField<Element = E>>(
        &self,
        k: &K,
        from: i64,
    ) -> Result<Self, Error> {
        if from < self.from {
            return Err(crate::internal("a sequence can only start later"));
        }
        let mut terms = Vec::with_capacity(self.terms.len());
        for term in &self.terms {
            let extension = ExtensionField::new(k, &term.modulus)?;
            let functions = FunctionField::new(&extension);
            let ratio = term.ratio(&functions)?;
            let mut passed = extension.one();
            for at in self.from..from {
                k.check()?;
                passed = extension.multiply(&passed, &value_at(&functions, &ratio, at)?)?;
            }
            terms.push(Term {
                multiplier: functions.scale(&term.multiplier, &passed)?,
                ..term.clone()
            });
        }
        Ok(Sequence { from, terms })
    }
}

/// `p` with its coefficients in the extension.
pub fn lift<K: Field>(
    k: &K,
    extension: &ExtensionField<'_, K>,
    p: &Polynomial<K::Element>,
) -> Result<Polynomial<Polynomial<K::Element>>, Error> {
    polynomial::map(k, extension, p, |c| Ok(extension.embed(c)))
}

/// The value of a rational function at an integer, not a pole.
pub fn value_at<K: Field>(
    f: &FunctionField<'_, K>,
    a: &Fraction<K::Element>,
    at: i64,
) -> Result<K::Element, Error> {
    let k = f.constants;
    let at = k.integer(at)?;
    let below = polynomial::evaluate(k, &a.denominator, &at)?;
    if k.is_zero(&below) {
        return Err(crate::internal("a value was asked for at a pole"));
    }
    k.divide(&polynomial::evaluate(k, &a.numerator, &at)?, &below)
}

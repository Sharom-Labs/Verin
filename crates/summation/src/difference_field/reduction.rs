//! A summand without a telescoper, reduced to a rational one:
//! `f(n) = g(n+1) - g(n) + r(n)`.
//!
//! The rational functions tried for `r` are combinations of `nⁱ/q(n)ʲ` for
//! one factor `q` of each class of denominators that occur, with `j` up to
//! the weight of the summand. So `Σ H(n)/n` becomes a sum of `1/n²` and a
//! polynomial in harmonic numbers, without adjoining anything first. This
//! finds a reduction of that kind if there is one, and claims nothing if
//! not. (For the complete theory see C. Schneider, J. Symbolic Computation
//! 72 (2016), 82-127.)

use verin_kernel::Error;

use super::{Element, Pair, Tower};
use crate::field::{ConstantField, Field, Fraction};
use crate::polynomial::{self, Polynomial};
use crate::shift::orbits;

/// The most rational functions tried together.
const CANDIDATES: usize = 24;

/// `f(n) = g(n+1) - g(n) + rest(n)`, checked.
#[derive(Clone, Debug, PartialEq)]
pub struct Reduction<E> {
    pub telescoper: Element<E>,
    pub rest: Fraction<E>,
}

impl<K: ConstantField> Tower<'_, K> {
    /// A reduction of `summand` in the tower of the first `level` sums.
    pub fn reduce(
        &self,
        level: usize,
        summand: &Element<K::Element>,
    ) -> Result<Option<Reduction<K::Element>>, Error> {
        let f = self.functions;
        let k = f.constants;
        if level == 0 {
            // A hypergeometric term does not telescope to a rational one.
            return Ok(None);
        }
        let Some(candidates) = self.candidates(level, summand)? else {
            return Ok(None);
        };
        let mut right = vec![summand.clone()];
        right.extend(candidates.iter().cloned().map(|r| self.rational(r)));
        let found = self.telescopers_in(level, &right)?;
        let Some((g, c)) = self.separate(found.basis)? else {
            return Ok(None);
        };
        // Δg = c₀ f + Σ cᵢ rᵢ
        let scale = k.inverse(&c[0])?;
        let telescoper = g.scale(f, &scale)?;
        let mut rest = f.zero();
        for (r, c) in candidates.iter().zip(&c[1..]) {
            let c = k.negate(&k.multiply(c, &scale)?)?;
            rest = f.add(&rest, &f.scale(r, &c)?)?;
        }
        let difference = summand.subtract(f, &self.rational(rest.clone()))?;
        Ok(self
            .telescopes(&difference, &telescoper)?
            .then_some(Reduction { telescoper, rest }))
    }

    /// A pair with `c₀ ≠ 0`. The pairs with `c₀ = 0` say which candidates
    /// have telescopers themselves; with them the coefficients of the
    /// slowest candidates are made zero, so that a sum such as that of
    /// `1/n`, which diverges, stays in `g`.
    fn separate(
        &self,
        mut pairs: Vec<Pair<K::Element>>,
    ) -> Result<Option<Pair<K::Element>>, Error> {
        let k = self.functions.constants;
        let Some(place) = pairs.iter().position(|(_, c)| !k.is_zero(&c[0])) else {
            return Ok(None);
        };
        let mut wanted = pairs.swap_remove(place);
        let width = wanted.1.len();
        for pair in &mut pairs {
            self.eliminate(pair, &wanted, 0)?;
        }
        for column in 1..width {
            k.check()?;
            let Some(place) = pairs.iter().position(|(_, c)| !k.is_zero(&c[column])) else {
                continue;
            };
            let pivot = pairs.swap_remove(place);
            self.eliminate(&mut wanted, &pivot, column)?;
            for pair in &mut pairs {
                self.eliminate(pair, &pivot, column)?;
            }
        }
        Ok(Some(wanted))
    }

    /// Subtracts the multiple of `pivot` that clears the column.
    fn eliminate(
        &self,
        pair: &mut Pair<K::Element>,
        pivot: &Pair<K::Element>,
        column: usize,
    ) -> Result<(), Error> {
        let f = self.functions;
        let k = f.constants;
        if k.is_zero(&pair.1[column]) {
            return Ok(());
        }
        let by = k.negate(&k.divide(&pair.1[column], &pivot.1[column])?)?;
        pair.0 = pair.0.add(f, &pivot.0.scale(f, &by)?)?;
        for (entry, c) in pair.1.iter_mut().zip(&pivot.1) {
            *entry = k.add(entry, &k.multiply(&by, c)?)?;
        }
        Ok(())
    }

    /// `nⁱ/qʲ`, the slowest to tend to zero first, for the denominators in the summand and its sums, or `None`
    /// when there are none or too many.
    fn candidates(
        &self,
        level: usize,
        summand: &Element<K::Element>,
    ) -> Result<Option<Vec<Fraction<K::Element>>>, Error> {
        let f = self.functions;
        let k = f.constants;
        let mut denominators = Vec::new();
        let mut weight = 1;
        for (key, coefficient) in summand.terms() {
            weight = weight.max(1 + key.sums.iter().sum::<u32>() as usize);
            denominators.push(f.polynomial(&coefficient.denominator));
        }
        for sum in &self.sums()[..level] {
            for (_, coefficient) in sum.terms() {
                denominators.push(f.polynomial(&coefficient.denominator));
            }
        }
        let mut highest = 0;
        for denominator in &denominators {
            for (_, multiplicity) in k.factor(&denominator.numerator)? {
                highest = highest.max(multiplicity);
            }
        }
        let fractions: Vec<&Fraction<K::Element>> = denominators.iter().collect();
        let mut found = Vec::new();
        for q in orbits(k, &fractions)?.representatives {
            let mut power = Polynomial::constant(k, k.one());
            for _ in 0..highest.saturating_mul(weight) {
                power = polynomial::multiply(k, &power, &q)?;
                for degree in (0..q.degree_or_zero()).rev() {
                    if found.len() == CANDIDATES {
                        return Ok(None);
                    }
                    let above = Polynomial::monomial(k, k.one(), degree);
                    let candidate = f.fraction(&above, &power)?;
                    // The representative may have a pole later on; a shift
                    // of it that has none is as good.
                    found.push(self.without_late_poles(candidate)?);
                }
            }
        }
        found.sort_by_key(|r| {
            r.denominator.degree_or_zero() as i64 - r.numerator.degree_or_zero() as i64
        });
        Ok((!found.is_empty()).then_some(found))
    }

    /// The fraction shifted so that its integer poles come before the start
    /// of the tower.
    fn without_late_poles(
        &self,
        value: Fraction<K::Element>,
    ) -> Result<Fraction<K::Element>, Error> {
        let f = self.functions;
        let last = crate::field::integer_roots(f.constants, &value.denominator)?
            .last()
            .copied();
        match last {
            Some(pole) if pole >= self.from => {
                crate::shift::shift_fraction(f, &value, pole - self.from + 1)
            }
            _ => Ok(value),
        }
    }
}

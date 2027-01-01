//! Telescoping in a tower, with constants: every `(g, c)` with
//! `g(n+1) - g(n) = Σ cᵢ fᵢ(n)`.
//!
//! Write `h` for the last sum, `h(n+1) = h(n) + β(n)`, and `g = Σ gⱼ hʲ`.
//!
//! - The degree of `g` is at most one more than that of the right side `f`:
//!   if `m = deg g > deg f`, the coefficient of `hᵐ` says that `gₘ` is a
//!   constant. If `m - 1 > deg f`, that of `hᵐ⁻¹` is
//!   `m gₘ β + gₘ₋₁(n+1) - gₘ₋₁(n) = 0`, so that `β` has a telescoper,
//!   which was excluded when `h` was adjoined.
//! - From the top down, each coefficient is a problem of the same kind in
//!   the smaller tower, with the solutions so far as further constants.
//! - Without sums, the coefficient `u` of a product with quotient `α`
//!   satisfies `α(n) u(n+1) - u(n) = Σ cᵢ rᵢ(n)`, and all rational `u` are
//!   found.
//!
//! A telescoper in the field of fractions of a tower without the sign is in
//! the tower: the distinct shifts of an irreducible denominator cannot
//! cancel (Karr 1981, section 3; M. Bronstein, On solutions of linear
//! ordinary difference equations in their coefficient field, J. Symbolic
//! Computation 29 (2000), 841-877).

use std::collections::BTreeSet;

use verin_kernel::Error;

use super::{Element, Key, Tower};
use crate::field::{ConstantField, Field};
use crate::polynomial;
use crate::recurrence::rational_solutions::rational_solutions;

/// `(g, c)` with `g(n+1) - g(n) = Σ cᵢ fᵢ(n)`.
pub type Pair<E> = (Element<E>, Vec<E>);

/// A basis of the pairs `(g, c)`. The pair `(1, 0)` is in their span.
#[derive(Clone, Debug)]
pub struct Solutions<E> {
    pub basis: Vec<Pair<E>>,
    /// A limit was met: there may be more.
    pub truncated: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Telescoper<E> {
    /// `g` with `g(n+1) - g(n) = f(n)`, checked.
    Found(Element<E>),
    /// No element of the tower is one, if `exhaustive`.
    Absent { exhaustive: bool },
}

impl<K: ConstantField> Tower<'_, K> {
    /// A telescoper of `f` in the tower, or the proof that there is none.
    pub fn telescoper(&self, f: &Element<K::Element>) -> Result<Telescoper<K::Element>, Error> {
        self.telescoper_in(self.sums().len(), f)
    }

    /// The same in the smaller tower with the first `level` sums, in which
    /// `f` has to be.
    pub fn telescoper_in(
        &self,
        level: usize,
        f: &Element<K::Element>,
    ) -> Result<Telescoper<K::Element>, Error> {
        let k = self.functions.constants;
        let found = self.telescopers_in(level, std::slice::from_ref(f))?;
        for (g, c) in &found.basis {
            if k.is_zero(&c[0]) {
                continue;
            }
            let g = g.scale(self.functions, &k.inverse(&c[0])?)?;
            if !self.telescopes(f, &g)? {
                let mut defined = self.is_defined(f)?;
                for sum in &self.sums()[..level] {
                    defined = defined && self.is_defined(sum)?;
                }
                if defined {
                    return Err(crate::internal("a telescoper fails its check"));
                }
                // The identity of functions does not reach the values.
                return Ok(Telescoper::Absent { exhaustive: false });
            }
            return Ok(Telescoper::Found(g));
        }
        Ok(Telescoper::Absent {
            exhaustive: self.is_exhaustive() && !found.truncated,
        })
    }

    /// Every `(g, c)` with `g(n+1) - g(n) = Σ cᵢ fᵢ(n)` and `g` in the
    /// tower. With `fᵢ(n)` the summand at shifted values of a parameter,
    /// a pair is a recurrence in the parameter for its definite sum.
    pub fn telescopers(
        &self,
        right: &[Element<K::Element>],
    ) -> Result<Solutions<K::Element>, Error> {
        self.telescopers_in(self.sums().len(), right)
    }

    /// The same in the smaller tower with the first `level` sums.
    pub fn telescopers_in(
        &self,
        level: usize,
        right: &[Element<K::Element>],
    ) -> Result<Solutions<K::Element>, Error> {
        let f = self.functions;
        let k = f.constants;
        k.check()?;
        let Some(last) = level.checked_sub(1) else {
            return self.solve_without_sums(right);
        };
        let degree = right.iter().map(|e| e.degree_in(last)).max().unwrap_or(0) + 1;
        let mut states = units(k, right.len());
        let mut truncated = false;
        for exponent in (0..=degree).rev() {
            let mut rest = Vec::with_capacity(states.len());
            for (g, c) in &states {
                let mut part = Element::zero();
                for (e, c) in right.iter().zip(c) {
                    let coefficient = e.coefficient_in(last, exponent);
                    part = part.add(f, &coefficient.scale(f, c)?)?;
                }
                let difference = self.shift(g)?.subtract(f, g)?;
                rest.push(part.subtract(f, &difference.coefficient_in(last, exponent))?);
            }
            let solved = self.telescopers_in(level - 1, &rest)?;
            truncated |= solved.truncated;
            states = self.combine(&states, solved.basis, right.len(), |g| {
                g.times_power(last, exponent)
            })?;
        }
        Ok(Solutions {
            basis: states,
            truncated,
        })
    }

    fn solve_without_sums(
        &self,
        right: &[Element<K::Element>],
    ) -> Result<Solutions<K::Element>, Error> {
        let f = self.functions;
        let k = f.constants;
        let mut keys: BTreeSet<Key> = right
            .iter()
            .flat_map(|e| e.terms().map(|(key, _)| key.clone()))
            .collect();
        keys.remove(&Key::default());
        // The constants come last, so that they add one pair only at the end.
        let keys: Vec<Key> = keys.into_iter().chain([Key::default()]).collect();
        let mut states = units(k, right.len());
        let mut truncated = false;
        for key in keys {
            let ratio = self.quotient(&key)?;
            // α u(n+1) - u(n) = r, times the denominator of α.
            let operator = [
                polynomial::negate(k, &ratio.denominator)?,
                ratio.numerator.clone(),
            ];
            let scale = f.polynomial(&ratio.denominator);
            let mut rest = Vec::with_capacity(states.len());
            for (_, c) in &states {
                let mut part = f.zero();
                for (e, c) in right.iter().zip(c) {
                    if let Some(value) = e.coefficient(&key) {
                        part = f.add(&part, &f.scale(value, c)?)?;
                    }
                }
                rest.push(f.multiply(&scale, &part)?);
            }
            let solved = rational_solutions(f, &operator, &rest)?;
            truncated |= solved.truncated;
            let basis = solved
                .basis
                .into_iter()
                .map(|(u, c)| (Element::new(f, key.clone(), u), c))
                .collect();
            states = self.combine(&states, basis, right.len(), |g| g)?;
        }
        Ok(Solutions {
            basis: states,
            truncated,
        })
    }

    /// The states combined with the constants of each solution, and `add`
    /// of its element added; `width` constants in each pair.
    fn combine(
        &self,
        states: &[Pair<K::Element>],
        solved: Vec<Pair<K::Element>>,
        width: usize,
        add: impl Fn(Element<K::Element>) -> Element<K::Element>,
    ) -> Result<Vec<Pair<K::Element>>, Error> {
        let f = self.functions;
        let k = f.constants;
        let mut next = Vec::with_capacity(solved.len());
        for (g, weights) in solved {
            let mut total = add(g);
            let mut constants = vec![k.zero(); width];
            for ((value, c), weight) in states.iter().zip(&weights) {
                if k.is_zero(weight) {
                    continue;
                }
                total = total.add(f, &value.scale(f, weight)?)?;
                for (slot, c) in constants.iter_mut().zip(c) {
                    *slot = k.add(slot, &k.multiply(weight, c)?)?;
                }
            }
            next.push((total, constants));
        }
        Ok(next)
    }
}

/// `(0, eᵢ)` for the unit vectors `eᵢ`.
fn units<K: ConstantField>(k: &K, count: usize) -> Vec<Pair<K::Element>> {
    (0..count)
        .map(|index| {
            let mut c = vec![k.zero(); count];
            c[index] = k.one();
            (Element::zero(), c)
        })
        .collect()
}

//! The checker's own term arithmetic for Gröbner basis claims: sorted term
//! lists over the Gaussian rationals, a monomial order written from its
//! definition, leading-term division, and S-polynomials. Independent of
//! `verin-polynomials`, so a bug has to exist in both to slip through.

use std::cmp::Ordering;

use verin_kernel::{Ctx, Error, IdMap};

use super::super::super::gaussian::Gaussian;

/// Reduction steps past which a check gives up (left inconclusive).
pub(crate) const MAXIMUM_STEPS: usize = 200_000;

/// A monomial order, by its code in certificates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Order {
    Lexicographic,
    GradedLexicographic,
    GradedReverseLexicographic,
}

impl Order {
    pub(crate) fn from_code(code: i64) -> Option<Order> {
        match code {
            0 => Some(Order::Lexicographic),
            1 => Some(Order::GradedLexicographic),
            2 => Some(Order::GradedReverseLexicographic),
            _ => None,
        }
    }

    /// `a` against `b`.
    pub(crate) fn compare(self, a: &[u32], b: &[u32]) -> Ordering {
        let degree = |m: &[u32]| m.iter().map(|&e| u64::from(e)).sum::<u64>();
        let lexicographic = || {
            for (x, y) in a.iter().zip(b) {
                if x != y {
                    return x.cmp(y);
                }
            }
            Ordering::Equal
        };
        match self {
            Order::Lexicographic => lexicographic(),
            Order::GradedLexicographic => degree(a).cmp(&degree(b)).then_with(lexicographic),
            Order::GradedReverseLexicographic => degree(a).cmp(&degree(b)).then_with(|| {
                for (x, y) in a.iter().zip(b).rev() {
                    if x != y {
                        // A smaller exponent in the last differing variable
                        // makes the larger monomial.
                        return y.cmp(x);
                    }
                }
                Ordering::Equal
            }),
        }
    }
}

/// Terms in decreasing order, nonzero coefficients, distinct monomials.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Terms {
    pub list: Vec<(Vec<u32>, Gaussian)>,
}

impl Terms {
    /// Sorts and combines `terms`.
    pub(crate) fn new(
        terms: Vec<(Vec<u32>, Gaussian)>,
        order: Order,
        ctx: &Ctx<'_>,
    ) -> Result<Terms, Error> {
        let mut sums: IdMap<Vec<u32>, Gaussian> = IdMap::default();
        for (monomial, value) in terms {
            let sum = match sums.remove(&monomial) {
                Some(old) => old.add(&value, ctx.run())?,
                None => value,
            };
            if !sum.is_zero() {
                sums.insert(monomial, sum);
            }
        }
        let mut list: Vec<_> = sums.into_iter().collect();
        list.sort_by(|x, y| order.compare(&y.0, &x.0));
        Ok(Terms { list })
    }

    pub(crate) fn is_zero(&self) -> bool {
        self.list.is_empty()
    }

    pub(crate) fn leading(&self) -> Option<&(Vec<u32>, Gaussian)> {
        self.list.first()
    }

    /// `self + factor * monomial * other`.
    pub(crate) fn add_multiple(
        &self,
        factor: &Gaussian,
        monomial: &[u32],
        other: &Terms,
        order: Order,
        ctx: &Ctx<'_>,
    ) -> Result<Terms, Error> {
        let mut terms = self.list.clone();
        for (exponents, value) in &other.list {
            let shifted = add_exponents(exponents, monomial)?;
            terms.push((shifted, value.multiply(factor, ctx.run())?));
        }
        Terms::new(terms, order, ctx)
    }

    /// The product.
    pub(crate) fn multiply(
        &self,
        other: &Terms,
        order: Order,
        ctx: &Ctx<'_>,
    ) -> Result<Terms, Error> {
        let mut terms = Vec::with_capacity(self.list.len() * other.list.len());
        for (a, x) in &self.list {
            ctx.check()?;
            for (b, y) in &other.list {
                let product = add_exponents(a, b)?;
                terms.push((product, x.multiply(y, ctx.run())?));
            }
        }
        Terms::new(terms, order, ctx)
    }
}

pub(crate) fn divides(divisor: &[u32], monomial: &[u32]) -> bool {
    divisor.iter().zip(monomial).all(|(d, m)| d <= m)
}

/// The remainder of `p` on division by `divisors` (all nonzero): leading
/// terms divisible by a divisor's leading term are cancelled, others move
/// to the remainder. `None` past [`MAXIMUM_STEPS`].
pub(crate) fn remainder(
    p: &Terms,
    divisors: &[Terms],
    order: Order,
    ctx: &Ctx<'_>,
) -> Result<Option<Terms>, Error> {
    let mut current = p.clone();
    let mut kept = Vec::new();
    let mut steps = 0;
    while let Some((monomial, value)) = current.leading().cloned() {
        steps += 1;
        if steps > MAXIMUM_STEPS {
            return Ok(None);
        }
        if steps % 256 == 0 {
            ctx.check()?;
        }
        let divisor = divisors.iter().find(|d| {
            d.leading()
                .is_some_and(|(lead, _)| divides(lead, &monomial))
        });
        match divisor {
            Some(divisor) => {
                let (lead, lead_value) = divisor.leading().expect("nonzero divisor");
                let shift: Vec<u32> = monomial.iter().zip(lead).map(|(m, l)| m - l).collect();
                let factor = value.divide(lead_value, ctx.run())?.negate();
                current = current.add_multiple(&factor, &shift, divisor, order, ctx)?;
            }
            None => {
                kept.push((monomial, value));
                current.list.remove(0);
            }
        }
    }
    Ok(Some(Terms { list: kept }))
}

/// The S-polynomial `lcm/lt(f) f - lcm/lt(g) g` of two nonzero
/// polynomials.
pub(crate) fn s_polynomial(
    f: &Terms,
    g: &Terms,
    order: Order,
    ctx: &Ctx<'_>,
) -> Result<Terms, Error> {
    let (lead_f, value_f) = f.leading().expect("nonzero");
    let (lead_g, value_g) = g.leading().expect("nonzero");
    let lcm: Vec<u32> = lead_f.iter().zip(lead_g).map(|(a, b)| *a.max(b)).collect();
    let shift_f: Vec<u32> = lcm.iter().zip(lead_f).map(|(l, a)| l - a).collect();
    let shift_g: Vec<u32> = lcm.iter().zip(lead_g).map(|(l, b)| l - b).collect();
    let zero = Terms { list: Vec::new() };
    let left = zero.add_multiple(&value_f.reciprocal(ctx.run())?, &shift_f, f, order, ctx)?;
    let right = value_g.reciprocal(ctx.run())?.negate();
    left.add_multiple(&right, &shift_g, g, order, ctx)
}

/// Whether two monomials share no variable.
pub(crate) fn coprime(a: &[u32], b: &[u32]) -> bool {
    a.iter().zip(b).all(|(x, y)| *x == 0 || *y == 0)
}

/// The exponents of a product. Overflow is an error, never a wrapped
/// exponent (B12 in docs/design/checker-extraction.md).
fn add_exponents(a: &[u32], b: &[u32]) -> Result<Vec<u32>, Error> {
    a.iter()
        .zip(b)
        .map(|(p, q)| {
            p.checked_add(*q).ok_or_else(|| {
                Error::new(
                    verin_kernel::ErrorKind::InsufficientEvidence,
                    "a Gröbner term's exponent is too large to check",
                )
            })
        })
        .collect()
}

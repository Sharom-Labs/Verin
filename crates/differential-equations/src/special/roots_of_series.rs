//! Power series to a few terms, for the polar parts of an argument.

use verin_kernel::Error;

use crate::field::{Field, Fraction};
use crate::polynomial::{self, Polynomial};

/// The order of a nonzero `a` at the zero of its variable, and the first
/// `count` coefficients of `a` divided by that power.
pub(super) fn expansion<K: Field>(
    k: &K,
    a: &Fraction<K::Element>,
    count: usize,
) -> Result<(i64, Vec<K::Element>), Error> {
    let lowest = |p: &Polynomial<K::Element>| {
        p.coefficients()
            .iter()
            .position(|c| !k.is_zero(c))
            .unwrap_or(0)
    };
    let (above, below) = (lowest(&a.numerator), lowest(&a.denominator));
    let inverse = k.inverse(&a.denominator.coefficient(k, below))?;
    let mut terms: Vec<K::Element> = Vec::with_capacity(count);
    for index in 0..count {
        k.check()?;
        let mut value = a.numerator.coefficient(k, above + index);
        for (back, term) in terms.iter().enumerate() {
            let c = a.denominator.coefficient(k, below + index - back);
            value = k.subtract(&value, &k.multiply(&c, term)?)?;
        }
        terms.push(k.multiply(&value, &inverse)?);
    }
    Ok((above as i64 - below as i64, terms))
}

/// `q` with `q² = series/series[0]` and `q[0] = 1`, as long as `series`.
pub(super) fn unit_square_root<K: Field>(
    k: &K,
    series: &[K::Element],
) -> Result<Vec<K::Element>, Error> {
    let Some(first) = series.first() else {
        return Ok(Vec::new());
    };
    let inverse = k.inverse(first)?;
    let half = k.ratio(1, 2)?;
    let mut root = vec![k.one()];
    for index in 1..series.len() {
        // 2 q₀ qₙ = aₙ - Σ_{0 < j < n} qⱼ qₙ₋ⱼ
        let mut value = k.multiply(&series[index], &inverse)?;
        for j in 1..index {
            value = k.subtract(&value, &k.multiply(&root[j], &root[index - j])?)?;
        }
        root.push(k.multiply(&value, &half)?);
    }
    Ok(root)
}

/// `a` in the coordinate `τ = x - at`.
pub(super) fn moved<K: Field>(
    k: &K,
    a: &Fraction<K::Element>,
    at: &K::Element,
) -> Result<Fraction<K::Element>, Error> {
    Ok(Fraction {
        numerator: polynomial::translate(k, &a.numerator, at)?,
        denominator: polynomial::translate(k, &a.denominator, at)?,
    })
}

/// `a` with the coefficients of its numerator and denominator reversed: the
/// expansion at infinity in `1/x`, divided by `x` to the difference of the
/// degrees.
pub(super) fn reversed<K: Field>(k: &K, a: &Fraction<K::Element>) -> Fraction<K::Element> {
    let turn = |p: &Polynomial<K::Element>| {
        Polynomial::new(k, p.coefficients().iter().rev().cloned().collect())
    };
    Fraction {
        numerator: turn(&a.numerator),
        denominator: turn(&a.denominator),
    }
}

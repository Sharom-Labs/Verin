//! Convergence of `Σ t(n)`, decided by theorems and never by values.
//!
//! For a hypergeometric term that does not vanish eventually, with
//! `t(n+1)/t(n) = c nᵈ (1 + A/n + O(1/n²))`:
//!
//! - `d < 0`, or `d = 0` and `|c| < 1`: absolutely (d'Alembert);
//! - `d > 0`, or `d = 0` and `|c| > 1`: the terms do not tend to zero;
//! - `c = 1`: exactly for `Re A < -1`, and then absolutely (Gauss's test,
//!   which contains Raabe's);
//! - `c = -1`: absolutely for `Re A < -1`, conditionally for
//!   `-1 ≤ Re A < 0` (Dirichlet's test: `(-1)ⁿ t(n)` is a constant times
//!   `n^A (1 + O(1/n))` and has bounded variation), and not for
//!   `Re A ≥ 0`, where the terms do not tend to zero.
//!
//! K. Knopp, Theory and Application of Infinite Series, 2nd edition, 1951,
//! sections 36, 37, 43, and 50.

use verin_kernel::{Error, Integer, Rational};

use super::growth::{bound, leading};
use crate::difference_field::{Element, Tower};
use crate::field::{ConstantField, Field, Fraction, FunctionField};

/// The theorem that decided.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Test {
    /// The quotients of consecutive terms have a limit below or above one.
    Ratio,
    Gauss,
    Dirichlet,
    /// The terms do not tend to zero.
    Terms,
    /// Comparison with `bⁿ n^A (log n)^m`.
    Comparison,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Convergence<E> {
    Absolute(Test),
    /// In the order of the index. For a quotient of consecutive terms, not
    /// absolutely; for a nested sum, whose terms are bounded only from
    /// above, that is not claimed.
    Conditional(Test),
    Divergent(Test),
    /// Exactly where the real part of this is negative; where not, the sum
    /// diverges.
    Where {
        negative_real_part: E,
        test: Test,
    },
    Undecided,
}

impl<E> Convergence<E> {
    /// `None` when it is not decided or depends on parameters.
    pub fn converges(&self) -> Option<bool> {
        match self {
            Convergence::Absolute(_) | Convergence::Conditional(_) => Some(true),
            Convergence::Divergent(_) => Some(false),
            Convergence::Where { .. } | Convergence::Undecided => None,
        }
    }
}

/// The convergence of a sum with this quotient of consecutive terms, for
/// terms that are not zero from some index on.
pub fn of_ratio<K: ConstantField>(
    f: &FunctionField<'_, K>,
    ratio: &Fraction<K::Element>,
) -> Result<Convergence<K::Element>, Error> {
    let k = f.constants;
    let run = k.ctx().run();
    let found = leading(f, ratio)?;
    if found.degree < 0 {
        return Ok(Convergence::Absolute(Test::Ratio));
    }
    if found.degree > 0 {
        return Ok(Convergence::Divergent(Test::Ratio));
    }
    let Some(scale) = k.rational_value(&found.scale) else {
        return Ok(Convergence::Undecided);
    };
    match scale.abs().subtract(&Rational::ONE, run)?.signum() {
        -1 => return Ok(Convergence::Absolute(Test::Ratio)),
        1 => return Ok(Convergence::Divergent(Test::Ratio)),
        _ => {}
    }
    let alternating = scale.signum() < 0;
    let Some(exponent) = k.rational_value(&found.next) else {
        return Ok(Convergence::Where {
            negative_real_part: if alternating {
                found.next
            } else {
                k.add(&found.next, &k.one())?
            },
            test: if alternating {
                Test::Dirichlet
            } else {
                Test::Gauss
            },
        });
    };
    let minus_one = Rational::from_integer(Integer::from_i64(-1));
    if exponent < minus_one {
        return Ok(Convergence::Absolute(Test::Gauss));
    }
    Ok(if exponent.signum() >= 0 {
        Convergence::Divergent(Test::Terms)
    } else if alternating {
        Convergence::Conditional(Test::Dirichlet)
    } else {
        Convergence::Divergent(Test::Gauss)
    })
}

/// The convergence of a sum of an element of a tower, where a comparison
/// shows it. The comparison never shows divergence: terms of the same size
/// can cancel.
pub fn of_element<K: ConstantField>(
    tower: &Tower<'_, K>,
    e: &Element<K::Element>,
) -> Result<Convergence<K::Element>, Error> {
    Ok(match bound(tower, e)? {
        Some(bound) if bound.is_summable() => Convergence::Absolute(Test::Comparison),
        _ => Convergence::Undecided,
    })
}

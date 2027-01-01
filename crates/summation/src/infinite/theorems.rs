//! Summation theorems for hypergeometric series: for each, how its
//! parameters are read from a series, and its statement.
//!
//! NIST Digital Library of Mathematical Functions, section 15.4 and 16.4;
//! W. N. Bailey, Generalized Hypergeometric Series, 1935, chapters II, III,
//! and IV. Where a statement there contains `Γ(1+a/2)/Γ(1+a)`, it is
//! written as `√π 2^(-a)/Γ((1+a)/2)` by the duplication formula, which has
//! no poles at the negative integers `a`; there both sides of a theorem are
//! analytic in `a`, so it holds there as well.

use verin_kernel::Error;

use super::hypergeometric::{Condition, Series, Value, is_ratio};
use crate::field::{ConstantField, Field};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Theorem {
    /// `₀F₀(;; z) = exp(z)`.
    Exponential,
    /// `₁F₀(a;; z) = (1-z)^(-a)`, DLMF 15.4.6.
    Binomial,
    /// `₂F₁(a, b; c; 1)`, DLMF 15.4.20.
    Gauss,
    /// `₂F₁(a, b; 1+a-b; -1)`, DLMF 15.4.26.
    Kummer,
    /// `₂F₁(a, b; (a+b+1)/2; 1/2)`, DLMF 15.4.28.
    GaussSecond,
    /// `₂F₁(a, 1-a; c; 1/2)`, DLMF 15.4.30.
    Bailey,
    /// `₃F₂(-n, a, b; c, 1+a+b-c-n; 1)`, DLMF 16.4.3.
    Saalschuetz,
    /// `₃F₂(a, b, c; 1+a-b, 1+a-c; 1)`, DLMF 16.4.4.
    Dixon,
    /// `₃F₂(a, b, c; (a+b+1)/2, 2c; 1)`, DLMF 16.4.6.
    Watson,
    /// `₃F₂(a, 1-a, c; e, 1+2c-e; 1)`, DLMF 16.4.7.
    Whipple,
    /// `₅F₄(a, 1+a/2, b, c, d; a/2, 1+a-b, 1+a-c, 1+a-d; 1)`, DLMF 16.4.9.
    Dougall,
}

/// A theorem for given parameters.
pub(super) struct Statement<E> {
    pub series: Series<E>,
    pub value: Value<E>,
    pub hypotheses: Vec<Condition<E>>,
}

/// Linear expressions in the parameters.
struct Linear<'k, K: Field>(&'k K);

impl<K: Field> Linear<'_, K> {
    /// `constant + Σ nᵢ/dᵢ eᵢ`.
    fn combine(
        &self,
        constant: (i64, i64),
        terms: &[(i64, i64, &K::Element)],
    ) -> Result<K::Element, Error> {
        let k = self.0;
        let mut total = k.ratio(constant.0, constant.1)?;
        for (numerator, denominator, e) in terms {
            total = k.add(&total, &k.multiply(&k.ratio(*numerator, *denominator)?, e)?)?;
        }
        Ok(total)
    }

    /// `constant + Σ nᵢ eᵢ`.
    fn sum(&self, constant: i64, terms: &[(i64, &K::Element)]) -> Result<K::Element, Error> {
        let terms: Vec<_> = terms.iter().map(|(n, e)| (*n, 1, *e)).collect();
        self.combine((constant, 1), &terms)
    }
}

/// The orders of `0..count`, all of them.
fn orders(count: usize) -> Vec<Vec<usize>> {
    let mut found = vec![Vec::new()];
    for _ in 0..count {
        found = found
            .into_iter()
            .flat_map(|order| {
                (0..count)
                    .filter(|index| !order.contains(index))
                    .map(|index| {
                        let mut longer = order.clone();
                        longer.push(index);
                        longer
                    })
                    .collect::<Vec<_>>()
            })
            .collect();
    }
    found
}

/// The theorems whose series may be this one, with their parameters. The
/// equations between the parameters are tested against the statement.
#[allow(clippy::type_complexity)]
pub(super) fn candidates<K: ConstantField>(
    k: &K,
    series: &Series<K::Element>,
) -> Result<Vec<(Theorem, Vec<K::Element>)>, Error> {
    let (upper, lower, z) = (&series.upper, &series.lower, &series.argument);
    let at_one = k.is_one(z);
    let mut found: Vec<(Theorem, Vec<K::Element>)> = Vec::new();
    match (upper.len(), lower.len()) {
        (0, 0) => found.push((Theorem::Exponential, vec![z.clone()])),
        (1, 0) => found.push((Theorem::Binomial, vec![upper[0].clone(), z.clone()])),
        (2, 1) => {
            for [a, b] in [[0, 1], [1, 0]] {
                let pair = vec![upper[a].clone(), upper[b].clone()];
                let with_lower = || {
                    let mut all = pair.clone();
                    all.push(lower[0].clone());
                    all
                };
                if at_one {
                    found.push((Theorem::Gauss, with_lower()));
                } else if is_ratio(k, z, -1, 1)? {
                    found.push((Theorem::Kummer, pair));
                } else if is_ratio(k, z, 1, 2)? {
                    found.push((Theorem::GaussSecond, pair.clone()));
                    found.push((Theorem::Bailey, vec![pair[0].clone(), lower[0].clone()]));
                }
            }
        }
        (3, 2) if at_one => {
            for order in orders(3) {
                let all: Vec<_> = order.iter().map(|&index| upper[index].clone()).collect();
                found.push((Theorem::Dixon, all.clone()));
                found.push((Theorem::Watson, all.clone()));
                for c in lower {
                    found.push((
                        Theorem::Whipple,
                        vec![all[0].clone(), all[2].clone(), c.clone()],
                    ));
                    found.push((
                        Theorem::Saalschuetz,
                        vec![
                            k.negate(&all[0])?,
                            all[1].clone(),
                            all[2].clone(),
                            c.clone(),
                        ],
                    ));
                }
            }
        }
        (5, 4) if at_one => {
            let linear = Linear(k);
            for order in orders(5) {
                let all: Vec<_> = order.iter().map(|&index| upper[index].clone()).collect();
                // Only one of the orders of b, c, and d.
                if !(order[2] < order[3] && order[3] < order[4])
                    || all[1] != linear.combine((1, 1), &[(1, 2, &all[0])])?
                {
                    continue;
                }
                found.push((
                    Theorem::Dougall,
                    vec![
                        all[0].clone(),
                        all[2].clone(),
                        all[3].clone(),
                        all[4].clone(),
                    ],
                ));
            }
        }
        _ => {}
    }
    let mut matching = Vec::new();
    for (theorem, parameters) in found {
        let stated = statement(k, theorem, &parameters)?.series;
        if stated.argument == *z && matches(&stated.upper, upper) && matches(&stated.lower, lower) {
            matching.push((theorem, parameters));
        }
    }
    Ok(matching)
}

/// Whether the lists are equal up to the order.
fn matches<E: PartialEq>(a: &[E], b: &[E]) -> bool {
    a.len() == b.len()
        && a.iter()
            .all(|x| a.iter().filter(|y| *y == x).count() == b.iter().filter(|y| *y == x).count())
}

pub(super) fn statement<K: ConstantField>(
    k: &K,
    theorem: Theorem,
    parameters: &[K::Element],
) -> Result<Statement<K::Element>, Error> {
    use Condition::{InBinomialDisk, InUnitDisk, NonnegativeInteger, NotNonpositiveInteger};
    use Condition::{PochhammerNonzero, PositiveRealPart};
    let linear = Linear(k);
    let series = |upper: Vec<K::Element>, lower: Vec<K::Element>, argument: K::Element| Series {
        upper,
        lower,
        argument,
    };
    let mut value = Value::one(k);
    Ok(match (theorem, parameters) {
        (Theorem::Exponential, [z]) => {
            value.exponential = Some(z.clone());
            Statement {
                series: series(vec![], vec![], z.clone()),
                value,
                hypotheses: vec![],
            }
        }
        (Theorem::Binomial, [a, z]) => {
            // On the circle the series converges for Re a < 1, except at
            // z = 1, and Abel's theorem gives the same value.
            let border = linear.sum(1, &[(-1, a)])?;
            let hypothesis = if is_ratio(k, z, -1, 1)? {
                PositiveRealPart(border)
            } else if k.rational_value(&border).is_some_and(|v| v.signum() <= 0) {
                InUnitDisk(z.clone())
            } else {
                InBinomialDisk {
                    argument: z.clone(),
                    border,
                }
            };
            value.powers = vec![(linear.sum(1, &[(-1, z)])?, k.negate(a)?)];
            Statement {
                series: series(vec![a.clone()], vec![], z.clone()),
                value,
                hypotheses: vec![hypothesis],
            }
        }
        (Theorem::Gauss, [a, b, c]) => {
            let excess = linear.sum(0, &[(1, c), (-1, a), (-1, b)])?;
            value.gammas = vec![
                (c.clone(), true),
                (excess.clone(), true),
                (linear.sum(0, &[(1, c), (-1, a)])?, false),
                (linear.sum(0, &[(1, c), (-1, b)])?, false),
            ];
            Statement {
                series: series(vec![a.clone(), b.clone()], vec![c.clone()], k.one()),
                value,
                hypotheses: vec![PositiveRealPart(excess), NotNonpositiveInteger(c.clone())],
            }
        }
        (Theorem::Kummer, [a, b]) => {
            let c = linear.sum(1, &[(1, a), (-1, b)])?;
            value.root_of_pi = 1;
            value.powers = vec![(k.integer(2)?, k.negate(a)?)];
            value.gammas = vec![
                (c.clone(), true),
                (linear.combine((1, 2), &[(1, 2, a)])?, false),
                (linear.combine((1, 1), &[(1, 2, a), (-1, 1, b)])?, false),
            ];
            Statement {
                series: series(vec![a.clone(), b.clone()], vec![c.clone()], k.integer(-1)?),
                value,
                hypotheses: vec![
                    PositiveRealPart(linear.sum(1, &[(-1, b)])?),
                    NotNonpositiveInteger(c),
                ],
            }
        }
        (Theorem::GaussSecond, [a, b]) => {
            let c = linear.combine((1, 2), &[(1, 2, a), (1, 2, b)])?;
            value.root_of_pi = 1;
            value.gammas = vec![
                (c.clone(), true),
                (linear.combine((1, 2), &[(1, 2, a)])?, false),
                (linear.combine((1, 2), &[(1, 2, b)])?, false),
            ];
            Statement {
                series: series(vec![a.clone(), b.clone()], vec![c.clone()], k.ratio(1, 2)?),
                value,
                hypotheses: vec![NotNonpositiveInteger(c)],
            }
        }
        (Theorem::Bailey, [a, c]) => {
            value.root_of_pi = 1;
            value.powers = vec![(k.integer(2)?, linear.sum(1, &[(-1, c)])?)];
            value.gammas = vec![
                (c.clone(), true),
                (linear.combine((0, 1), &[(1, 2, a), (1, 2, c)])?, false),
                (linear.combine((1, 2), &[(-1, 2, a), (1, 2, c)])?, false),
            ];
            Statement {
                series: series(
                    vec![a.clone(), linear.sum(1, &[(-1, a)])?],
                    vec![c.clone()],
                    k.ratio(1, 2)?,
                ),
                value,
                hypotheses: vec![NotNonpositiveInteger(c.clone())],
            }
        }
        (Theorem::Saalschuetz, [n, a, b, c]) => {
            let without_a = linear.sum(0, &[(1, c), (-1, a)])?;
            let without_b = linear.sum(0, &[(1, c), (-1, b)])?;
            let without_both = linear.sum(0, &[(1, c), (-1, a), (-1, b)])?;
            value.pochhammers = vec![
                (without_a, n.clone(), true),
                (without_b, n.clone(), true),
                (c.clone(), n.clone(), false),
                (without_both.clone(), n.clone(), false),
            ];
            Statement {
                series: series(
                    vec![k.negate(n)?, a.clone(), b.clone()],
                    vec![
                        c.clone(),
                        linear.sum(1, &[(1, a), (1, b), (-1, c), (-1, n)])?,
                    ],
                    k.one(),
                ),
                value,
                // (1+a+b-c-n)_j ≠ 0 for j ≤ n says (c-a-b)_n ≠ 0.
                hypotheses: vec![
                    NonnegativeInteger(n.clone()),
                    PochhammerNonzero {
                        base: c.clone(),
                        count: n.clone(),
                    },
                    PochhammerNonzero {
                        base: without_both,
                        count: n.clone(),
                    },
                ],
            }
        }
        (Theorem::Dixon, [a, b, c]) => {
            let d = linear.sum(1, &[(1, a), (-1, b)])?;
            let e = linear.sum(1, &[(1, a), (-1, c)])?;
            let excess = linear.combine((1, 1), &[(1, 2, a), (-1, 1, b), (-1, 1, c)])?;
            value.root_of_pi = 1;
            value.powers = vec![(k.integer(2)?, k.negate(a)?)];
            value.gammas = vec![
                (excess.clone(), true),
                (d.clone(), true),
                (e.clone(), true),
                (linear.combine((1, 2), &[(1, 2, a)])?, false),
                (linear.sum(1, &[(1, a), (-1, b), (-1, c)])?, false),
                (linear.combine((1, 1), &[(1, 2, a), (-1, 1, b)])?, false),
                (linear.combine((1, 1), &[(1, 2, a), (-1, 1, c)])?, false),
            ];
            Statement {
                series: series(
                    vec![a.clone(), b.clone(), c.clone()],
                    vec![d.clone(), e.clone()],
                    k.one(),
                ),
                value,
                hypotheses: vec![
                    PositiveRealPart(excess),
                    NotNonpositiveInteger(d),
                    NotNonpositiveInteger(e),
                ],
            }
        }
        (Theorem::Watson, [a, b, c]) => {
            let middle = linear.combine((1, 2), &[(1, 2, a), (1, 2, b)])?;
            let double = linear.sum(0, &[(2, c)])?;
            let excess = linear.combine((1, 2), &[(1, 1, c), (-1, 2, a), (-1, 2, b)])?;
            value.root_of_pi = 1;
            value.gammas = vec![
                (linear.combine((1, 2), &[(1, 1, c)])?, true),
                (middle.clone(), true),
                (excess.clone(), true),
                (linear.combine((1, 2), &[(1, 2, a)])?, false),
                (linear.combine((1, 2), &[(1, 2, b)])?, false),
                (linear.combine((1, 2), &[(1, 1, c), (-1, 2, a)])?, false),
                (linear.combine((1, 2), &[(1, 1, c), (-1, 2, b)])?, false),
            ];
            Statement {
                series: series(
                    vec![a.clone(), b.clone(), c.clone()],
                    vec![middle.clone(), double.clone()],
                    k.one(),
                ),
                value,
                hypotheses: vec![
                    PositiveRealPart(excess),
                    NotNonpositiveInteger(middle),
                    NotNonpositiveInteger(double),
                ],
            }
        }
        (Theorem::Whipple, [a, c, e]) => {
            let other = linear.sum(1, &[(2, c), (-1, e)])?;
            value.root_of_pi = 2;
            value.powers = vec![(k.integer(2)?, linear.sum(1, &[(-2, c)])?)];
            value.gammas = vec![
                (e.clone(), true),
                (other.clone(), true),
                (linear.combine((0, 1), &[(1, 2, a), (1, 2, e)])?, false),
                (
                    linear.combine((1, 2), &[(1, 2, a), (1, 1, c), (-1, 2, e)])?,
                    false,
                ),
                (linear.combine((1, 2), &[(-1, 2, a), (1, 2, e)])?, false),
                (
                    linear.combine((1, 1), &[(1, 1, c), (-1, 2, a), (-1, 2, e)])?,
                    false,
                ),
            ];
            Statement {
                series: series(
                    vec![a.clone(), linear.sum(1, &[(-1, a)])?, c.clone()],
                    vec![e.clone(), other.clone()],
                    k.one(),
                ),
                value,
                hypotheses: vec![
                    PositiveRealPart(c.clone()),
                    NotNonpositiveInteger(e.clone()),
                    NotNonpositiveInteger(other),
                ],
            }
        }
        (Theorem::Dougall, [a, b, c, d]) => {
            let half = linear.combine((0, 1), &[(1, 2, a)])?;
            let excess = linear.sum(1, &[(1, a), (-1, b), (-1, c), (-1, d)])?;
            let lower = [b, c, d]
                .iter()
                .map(|e| linear.sum(1, &[(1, a), (-1, *e)]))
                .collect::<Result<Vec<_>, _>>()?;
            value.gammas = vec![
                (lower[0].clone(), true),
                (lower[1].clone(), true),
                (lower[2].clone(), true),
                (excess.clone(), true),
                (linear.sum(1, &[(1, a)])?, false),
                (linear.sum(1, &[(1, a), (-1, b), (-1, c)])?, false),
                (linear.sum(1, &[(1, a), (-1, b), (-1, d)])?, false),
                (linear.sum(1, &[(1, a), (-1, c), (-1, d)])?, false),
            ];
            let mut hypotheses = vec![
                PositiveRealPart(excess),
                NotNonpositiveInteger(half.clone()),
            ];
            hypotheses.extend(lower.iter().cloned().map(NotNonpositiveInteger));
            let mut all_lower = vec![half];
            all_lower.extend(lower);
            Statement {
                series: series(
                    vec![
                        a.clone(),
                        linear.combine((1, 1), &[(1, 2, a)])?,
                        b.clone(),
                        c.clone(),
                        d.clone(),
                    ],
                    all_lower,
                    k.one(),
                ),
                value,
                hypotheses,
            }
        }
        _ => {
            return Err(crate::internal(
                "a summation theorem has the wrong number of parameters",
            ));
        }
    })
}

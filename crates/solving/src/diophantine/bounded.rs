//! Enumerate small, proved integer boxes. Linear inequalities propagate
//! one-sided bounds; a diagonal quadratic bounds each coordinate once the
//! other coordinates' terms have a lower bound. The original qualifiers
//! are still applied by the request filter.

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, Integer, NodeView};

use crate::{
    build, polynomial,
    value::{self, Case},
};

const MAX_COORDINATE: i128 = 1 << 12;
const MAX_POINTS: usize = 8192;
const MAX_TERMS: usize = 128;
const MAX_COEFFICIENT: i128 = 1 << 20;
const MAX_DEGREE: u32 = 8;

type Interval = (Option<i128>, Option<i128>);
type Terms = Vec<(Vec<u32>, i128)>;
type Diagonal = Vec<(i128, i128)>;

#[derive(Clone, Copy)]
enum Relation {
    Equal,
    AtMost,
    Less,
}

struct Test {
    terms: Terms,
    relation: Relation,
}

/// Check totality before expanding; also bound the raw expression and the
/// number and degree of monomials before collecting like terms.
fn shape(
    ctx: &Ctx<'_>,
    e: Expr,
    vars: &[Expr],
    fuel: &mut usize,
) -> Result<Option<(u32, usize)>, Error> {
    if *fuel == 0 {
        return Ok(None);
    }
    *fuel -= 1;
    ctx.check()?;
    if vars.contains(&e) {
        return Ok(Some((1, 1)));
    }
    let (degree, count) = match ctx.view(e)? {
        NodeView::Integer(n) if n.bit_length() <= 64 => (0, 1),
        NodeView::Call {
            function,
            arguments,
        } if function == F::Add.id() || function == F::Multiply.id() => {
            let sum = function == F::Add.id();
            let (mut degree, mut count) = (0u32, usize::from(!sum));
            for &arg in arguments {
                let Some((d, c)) = shape(ctx, arg, vars, fuel)? else {
                    return Ok(None);
                };
                if sum {
                    degree = degree.max(d);
                    count += c;
                } else {
                    degree += d;
                    count *= c;
                }
                if degree > MAX_DEGREE || count > MAX_TERMS {
                    return Ok(None);
                }
            }
            (degree, count)
        }
        NodeView::Call {
            function,
            arguments: [base, pow],
        } if function == F::Power.id() => {
            let NodeView::Integer(n) = ctx.view(*pow)? else {
                return Ok(None);
            };
            let Some(n) = n
                .to_i64()
                .and_then(|n| u32::try_from(n).ok())
                .filter(|n| (1..=MAX_DEGREE).contains(n))
            else {
                return Ok(None);
            };
            let Some((d, c)) = shape(ctx, *base, vars, fuel)? else {
                return Ok(None);
            };
            (d * n, c.saturating_pow(n))
        }
        _ => return Ok(None),
    };
    Ok((degree <= MAX_DEGREE && count <= MAX_TERMS).then_some((degree, count)))
}

fn terms(ctx: &Ctx<'_>, form: Expr, vars: &[Expr]) -> Result<Option<Terms>, Error> {
    if shape(ctx, form, vars, &mut 512)?.is_none() {
        return Ok(None);
    }
    let Some(poly) = polynomial::read(ctx, form, vars)? else {
        return Ok(None);
    };
    if poly.terms.len() > MAX_TERMS || poly.total_degree() > MAX_DEGREE {
        return Ok(None);
    }
    let mut terms = Vec::with_capacity(poly.terms.len());
    for (powers, coefficient) in poly.terms {
        let NodeView::Integer(n) = ctx.view(coefficient)? else {
            return Ok(None);
        };
        let Some(n) = n
            .to_i64()
            .map(i128::from)
            .filter(|n| n.abs() <= MAX_COEFFICIENT)
        else {
            return Ok(None);
        };
        terms.push((powers, n));
    }
    Ok(Some(terms))
}

/// Read a separable quadratic as `Σ(aᵢxᵢ² + bᵢxᵢ) + c`.
fn diagonal(terms: &Terms, n: usize) -> Option<(Diagonal, i128)> {
    let mut coefficients = vec![(0, 0); n];
    let mut constant = 0;
    for (exponents, k) in terms {
        let mut nonzero = exponents
            .iter()
            .copied()
            .enumerate()
            .filter(|&(_, power)| power != 0);
        if let Some((i, power)) = nonzero.next() {
            if nonzero.next().is_some() {
                return None;
            }
            match power {
                1 => coefficients[i].1 = *k,
                2 => coefficients[i].0 = *k,
                _ => return None,
            }
        } else {
            constant = *k;
        }
    }
    Some((coefficients, constant))
}

fn update(slot: &mut Option<i128>, bound: i128, lower: bool) {
    if bound.abs() <= MAX_COORDINATE {
        *slot = Some(slot.map_or(bound, |old| {
            if lower {
                old.max(bound)
            } else {
                old.min(bound)
            }
        }));
    }
}

/// Propagate one inequality `Σ(aᵢxᵢ² + bᵢxᵢ) + c ≤ 0`.
fn narrow(bounds: &mut [Interval], coefficients: &[(i128, i128)], constant: i128) -> bool {
    let minimum = |&(a, b): &(i128, i128), &(lo, hi): &Interval| match (a, b.cmp(&0)) {
        (a, _) if a > 0 => Some(-(b * b + 4 * a - 1) / (4 * a)),
        (0, std::cmp::Ordering::Greater) => lo.map(|x| b * x),
        (0, std::cmp::Ordering::Less) => hi.map(|x| b * x),
        (0, std::cmp::Ordering::Equal) => Some(0),
        _ => None,
    };
    for (i, &(a, b)) in coefficients.iter().enumerate() {
        if a < 0 || (a == 0 && b == 0) {
            continue;
        }
        let rhs = coefficients
            .iter()
            .zip(bounds.iter())
            .enumerate()
            .filter(|&(j, _)| j != i)
            .try_fold(-constant, |rhs, (_, (coef, range))| {
                Some(rhs - minimum(coef, range)?)
            });
        let Some(rhs) = rhs else { continue };
        let (lo, hi) = &mut bounds[i];
        if a == 0 {
            if b > 0 {
                update(hi, rhs.div_euclid(b), false);
            } else {
                update(lo, -rhs.div_euclid(-b), true);
            }
        } else {
            // (2ax+b)^2 ≤ b² + 4a·rhs; integer square root rounds inward.
            let d = b * b + 4 * a * rhs;
            if d < 0 {
                return false;
            }
            let r = (d as u128).isqrt() as i128;
            update(lo, -(r + b).div_euclid(2 * a), true);
            update(hi, (r - b).div_euclid(2 * a), false);
        }
        if matches!((*lo,*hi), (Some(lo), Some(hi)) if lo > hi) {
            return false;
        }
    }
    true
}

pub(crate) fn solve(
    ctx: &Ctx<'_>,
    forms: &[Expr],
    qualifiers: &[Expr],
    vars: &[Expr],
) -> Result<Option<Vec<Case>>, Error> {
    let mut tests = Vec::new();
    for &form in forms {
        let Some(terms) = terms(ctx, form, vars)? else {
            return Ok(None);
        };
        tests.push(Test {
            terms,
            relation: Relation::Equal,
        });
    }
    for &test in qualifiers {
        let NodeView::Call {
            function,
            arguments: [left, right],
        } = ctx.view(test)?
        else {
            continue;
        };
        let (lhs, rhs, relation) = if function == F::Less.id() {
            (*left, *right, Relation::Less)
        } else if function == F::LessOrEqual.id() {
            (*left, *right, Relation::AtMost)
        } else if function == F::Greater.id() {
            (*right, *left, Relation::Less)
        } else if function == F::GreaterOrEqual.id() {
            (*right, *left, Relation::AtMost)
        } else {
            continue;
        };
        // Do not count a canceled rational pole as a total polynomial.
        if shape(ctx, lhs, vars, &mut 512)?.is_none() || shape(ctx, rhs, vars, &mut 512)?.is_none()
        {
            continue;
        }
        let difference = build::subtract(ctx, lhs, rhs)?;
        if let Some(terms) = terms(ctx, difference, vars)? {
            tests.push(Test { terms, relation });
        }
    }
    let envelopes = tests
        .iter()
        .filter_map(|test| diagonal(&test.terms, vars.len()).map(|(cs, c)| (cs, c, test.relation)))
        .collect::<Vec<_>>();
    let mut bounds = vec![(None, None); vars.len()];
    for _ in 0..vars.len() {
        let previous = bounds.clone();
        for (cs, c, rel) in &envelopes {
            ctx.check()?;
            let c = *c + i128::from(matches!(rel, Relation::Less));
            if !narrow(&mut bounds, cs, c)
                || (matches!(rel, Relation::Equal) && {
                    let opposite = cs.iter().map(|&(a, b)| (-a, -b)).collect::<Vec<_>>();
                    !narrow(&mut bounds, &opposite, -c)
                })
            {
                return value::always(ctx, value::empty_set(ctx)?).map(Some);
            }
        }
        if previous == bounds {
            break;
        }
    }
    let mut size = 1;
    let mut ranges = Vec::with_capacity(bounds.len());
    for (lo, hi) in bounds {
        let (Some(lo), Some(hi)) = (lo, hi) else {
            return Ok(None);
        };
        size *= (hi - lo + 1) as usize;
        if size > MAX_POINTS {
            return Ok(None);
        }
        ranges.push((lo, hi));
    }
    let mut points = Vec::new();
    let mut coordinates = vec![0; ranges.len()];
    for mut index in 0..size {
        ctx.check()?;
        for (x, &(lo, hi)) in coordinates.iter_mut().zip(&ranges) {
            let width = (hi - lo + 1) as usize;
            *x = lo + (index % width) as i128;
            index /= width;
        }
        // Coordinate, degree, term-count and coefficient caps fit i128.
        if tests.iter().all(|test| {
            let result: i128 = test
                .terms
                .iter()
                .map(|(powers, c)| {
                    powers
                        .iter()
                        .zip(&coordinates)
                        .fold(*c, |acc, (&power, &x)| acc * x.pow(power))
                })
                .sum();
            match test.relation {
                Relation::Equal => result == 0,
                Relation::AtMost => result <= 0,
                Relation::Less => result < 0,
            }
        }) {
            let point = coordinates
                .iter()
                .map(|&x| ctx.integer(Integer::from_i128(x)))
                .collect::<Result<Vec<_>, _>>()?;
            points.push(value::element(ctx, &point)?);
        }
    }
    value::always(ctx, value::finite_set(ctx, &points)?).map(Some)
}

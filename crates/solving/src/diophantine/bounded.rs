//! Enumerate small, proved integer boxes. Linear inequalities propagate
//! one-sided bounds; a diagonal quadratic bounds each coordinate once the
//! other coordinates' terms have a lower bound. The original qualifiers
//! are still applied by the request filter.

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, Integer, NodeView};

use crate::{
    build,
    polynomial::{self, Polynomial},
    value::{self, Case},
};

const MAX_COORDINATE: i128 = 1 << 12;
const MAX_POINTS: usize = 8192;
const MAX_TERMS: usize = 128;
const MAX_COEFFICIENT: i128 = 1 << 20;
const MAX_DEGREE: u32 = 8;

type Interval = (Option<i128>, Option<i128>);
type Terms = Vec<(Vec<u32>, i128)>;
pub(crate) const MAX_UNKNOWNS: usize = 8;
type Diagonal = [(i128, i128); MAX_UNKNOWNS];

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
    integer_terms(ctx, poly)
}

fn integer_coefficient(ctx: &Ctx<'_>, coefficient: Expr) -> Result<Option<i128>, Error> {
    let NodeView::Integer(n) = ctx.view(coefficient)? else {
        return Ok(None);
    };
    Ok(n.to_i64()
        .map(i128::from)
        .filter(|n| n.abs() <= MAX_COEFFICIENT))
}

fn integer_terms(ctx: &Ctx<'_>, poly: Polynomial) -> Result<Option<Terms>, Error> {
    if poly.terms.len() > MAX_TERMS || poly.total_degree() > MAX_DEGREE {
        return Ok(None);
    }
    let mut terms = Vec::with_capacity(poly.terms.len());
    for (powers, coefficient) in poly.terms {
        let Some(n) = integer_coefficient(ctx, coefficient)? else {
            return Ok(None);
        };
        terms.push((powers, n));
    }
    Ok(Some(terms))
}

/// Collect the coefficients of a separable quadratic, or decline a mixed
/// term or higher power.
fn diagonal_term(
    diagonal: &mut Diagonal,
    constant: &mut i128,
    powers: &[u32],
    k: i128,
) -> Option<()> {
    let mut nonzero = powers.iter().copied().enumerate().filter(|&(_, p)| p != 0);
    if let Some((i, power)) = nonzero.next() {
        if nonzero.next().is_some() {
            return None;
        }
        match power {
            1 => diagonal[i].1 = k,
            2 => diagonal[i].0 = k,
            _ => return None,
        }
    } else {
        *constant = k;
    }
    Some(())
}

fn diagonal(terms: &Terms) -> Option<(Diagonal, i128)> {
    let (mut coefficients, mut constant) = ([(0, 0); MAX_UNKNOWNS], 0);
    for (powers, k) in terms {
        diagonal_term(&mut coefficients, &mut constant, powers, *k)?;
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

/// An order comparison can supply an envelope; disequalities and membership
/// tests are handled by the result filter, not this search.
fn comparison(ctx: &Ctx<'_>, test: Expr) -> Result<Option<(Expr, Expr, Relation)>, Error> {
    let NodeView::Call {
        function,
        arguments: [left, right],
    } = ctx.view(test)?
    else {
        return Ok(None);
    };
    Ok(if function == F::Less.id() {
        Some((*left, *right, Relation::Less))
    } else if function == F::LessOrEqual.id() {
        Some((*left, *right, Relation::AtMost))
    } else if function == F::Greater.id() {
        Some((*right, *left, Relation::Less))
    } else if function == F::GreaterOrEqual.id() {
        Some((*right, *left, Relation::AtMost))
    } else {
        None
    })
}

pub(crate) fn has_order(ctx: &Ctx<'_>, constraints: &[Expr]) -> Result<bool, Error> {
    for &test in constraints {
        if comparison(ctx, test)?.is_some() {
            return Ok(true);
        }
    }
    Ok(false)
}

pub(crate) fn solve_qualified(
    ctx: &Ctx<'_>,
    forms: &[Expr],
    qualifiers: &[Expr],
    vars: &[Expr],
    local: &[(Expr, Expr)],
) -> Result<Option<Vec<Case>>, Error> {
    let mut tests = Vec::new();
    for &test in qualifiers {
        let Some((mut lhs, mut rhs, relation)) = comparison(ctx, test)? else {
            continue;
        };
        if !local.is_empty() {
            lhs = verin_rewriting::substitute_exact(ctx, lhs, local)?;
            rhs = verin_rewriting::substitute_exact(ctx, rhs, local)?;
        }
        // Do not count a canceled rational pole as a total polynomial.
        let (Some((l, _)), Some((r, _))) = (
            shape(ctx, lhs, vars, &mut 512)?,
            shape(ctx, rhs, vars, &mut 512)?,
        ) else {
            continue;
        };
        if l == 0 && r == 0 {
            continue;
        }
        let difference = build::subtract(ctx, lhs, rhs)?;
        if let Some(terms) = terms(ctx, difference, vars)? {
            tests.push(Test { terms, relation });
        }
    }
    if tests.is_empty() {
        return Ok(None);
    }
    let qualifiers = tests.len();
    for &form in forms {
        let Some(terms) = terms(ctx, form, vars)? else {
            return Ok(None);
        };
        tests.push(Test {
            terms,
            relation: Relation::Equal,
        });
    }
    tests.rotate_left(qualifiers);
    solve(ctx, &tests, vars.len())
}

/// Equality-only fallback, after the lattice and conic solvers. Test whether
/// these already-read polynomials can enclose a box, using only stack space.
/// Recheck totality and the expansion budget on the original forms before
/// enumeration, just as for the qualified search.
pub(crate) fn solve_equations(
    ctx: &Ctx<'_>,
    forms: &[Expr],
    polynomials: &[Polynomial],
    vars: &[Expr],
) -> Result<Option<Vec<Case>>, Error> {
    let n = vars.len();
    let mut bounds = [(None, None); MAX_UNKNOWNS];
    let mut inconsistent = false;
    'propagate: for _ in 0..n {
        let previous = bounds;
        for p in polynomials {
            ctx.check()?;
            let Some((cs, c)) = polynomial_diagonal(ctx, p)? else {
                continue;
            };
            if !narrow_equal(&mut bounds[..n], &cs, c) {
                inconsistent = true;
                break 'propagate;
            }
        }
        if bounds[..n]
            .iter()
            .all(|(lo, hi)| lo.is_some() && hi.is_some())
        {
            break;
        }
        if bounds == previous {
            return Ok(None);
        }
    }
    if !inconsistent
        && bounds[..n]
            .iter()
            .any(|(lo, hi)| lo.is_none() || hi.is_none())
    {
        return Ok(None);
    }
    let mut tests = Vec::new();
    for (&form, poly) in forms.iter().zip(polynomials) {
        if shape(ctx, form, vars, &mut 512)?.is_none() {
            return Ok(None);
        }
        let Some(terms) = integer_terms(ctx, poly.clone())? else {
            return Ok(None);
        };
        tests.push(Test {
            terms,
            relation: Relation::Equal,
        });
    }
    if inconsistent {
        return value::always(ctx, value::empty_set(ctx)?).map(Some);
    }
    enumerate(ctx, &tests, &bounds[..n])
}

fn polynomial_diagonal(
    ctx: &Ctx<'_>,
    poly: &Polynomial,
) -> Result<Option<(Diagonal, i128)>, Error> {
    if poly.terms.len() > MAX_TERMS {
        return Ok(None);
    }
    let (mut coefficients, mut constant) = ([(0, 0); MAX_UNKNOWNS], 0);
    for (powers, coefficient) in &poly.terms {
        let Some(k) = integer_coefficient(ctx, *coefficient)? else {
            return Ok(None);
        };
        if diagonal_term(&mut coefficients, &mut constant, powers, k).is_none() {
            return Ok(None);
        }
    }
    Ok(Some((coefficients, constant)))
}

fn narrow_equal(bounds: &mut [Interval], cs: &Diagonal, c: i128) -> bool {
    let n = bounds.len();
    narrow(bounds, &cs[..n], c) && narrow(bounds, &cs.map(|(a, b)| (-a, -b))[..n], -c)
}

fn solve(ctx: &Ctx<'_>, tests: &[Test], n: usize) -> Result<Option<Vec<Case>>, Error> {
    let envelopes = tests
        .iter()
        .filter_map(|test| diagonal(&test.terms).map(|(cs, c)| (cs, c, test.relation)))
        .collect::<Vec<_>>();
    let mut bounds = [(None, None); MAX_UNKNOWNS];
    for _ in 0..n {
        let previous = bounds;
        for (cs, c, rel) in &envelopes {
            ctx.check()?;
            let c = *c + i128::from(matches!(rel, Relation::Less));
            let consistent = if matches!(rel, Relation::Equal) {
                narrow_equal(&mut bounds[..n], cs, c)
            } else {
                narrow(&mut bounds[..n], &cs[..n], c)
            };
            if !consistent {
                return value::always(ctx, value::empty_set(ctx)?).map(Some);
            }
        }
        if previous == bounds {
            break;
        }
    }
    enumerate(ctx, tests, &bounds[..n])
}

fn enumerate(
    ctx: &Ctx<'_>,
    tests: &[Test],
    bounds: &[Interval],
) -> Result<Option<Vec<Case>>, Error> {
    let mut size = 1;
    let mut ranges = [(0, 0); MAX_UNKNOWNS];
    for (&(lo, hi), range) in bounds.iter().zip(&mut ranges) {
        let (Some(lo), Some(hi)) = (lo, hi) else {
            return Ok(None);
        };
        size *= (hi - lo + 1) as usize;
        if size > MAX_POINTS {
            return Ok(None);
        }
        *range = (lo, hi);
    }
    let mut points = Vec::new();
    let ranges = &ranges[..bounds.len()];
    let mut coordinates = [0; MAX_UNKNOWNS];
    let coordinates = &mut coordinates[..bounds.len()];
    for mut index in 0..size {
        ctx.check()?;
        for (x, &(lo, hi)) in coordinates.iter_mut().zip(ranges) {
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
                        .zip(coordinates.iter())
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

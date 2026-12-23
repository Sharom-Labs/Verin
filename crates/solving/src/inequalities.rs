//! Restrict an existing one-real-parameter family by a polynomial sign
//! chart. A cell is either one cut or an open interval between cuts.
//! Samples decide signs only after every possible zero and pole is isolated.
use std::{cmp::Ordering, collections::HashMap};

use verin_checking::checkers::roots::minimal::area;
use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, NodeView, Rational, StandardDomain,
    SymbolOptions, Truth, Value,
};

use crate::{build, domain, magnitude, polynomial, value};

struct Constraint {
    test: Expr,
    roots: Vec<Expr>,
    poles: Vec<Expr>,
    includes_zeros: bool,
}

type RationalRange = (Rational, Rational);
type Bounds = HashMap<(Expr, u64), Option<RationalRange>>;

fn bounds(
    ctx: &Ctx<'_>,
    cache: &mut Bounds,
    cut: Expr,
    bits: u64,
) -> Result<Option<RationalRange>, Error> {
    if let Some(q) = build::rational_value(ctx, cut)? {
        return Ok(Some((q.clone(), q)));
    }
    if let Some(old) = cache.get(&(cut, bits)) {
        return Ok(old.clone());
    }
    let result = match area(ctx, cut, bits) {
        Ok(b) => b.map(|b| (b.real_lower, b.real_upper)),
        Err(error) if matches!(error.kind, ErrorKind::PrecisionNotReached) => None,
        Err(error) => return Err(error),
    };
    cache.insert((cut, bits), result.clone());
    Ok(result)
}

/// Order two canonical real roots and leave a rational strictly between
/// them. This is an exact comparison by disjoint certified enclosures;
/// a precision limit leaves the sign chart unsolved.
fn separate(
    ctx: &Ctx<'_>,
    cache: &mut Bounds,
    a: Expr,
    b: Expr,
) -> Result<Option<(Ordering, Option<RationalRange>)>, Error> {
    if a == b {
        return Ok(Some((Ordering::Equal, None)));
    }
    for bits in [32, 64, 128, 256, 512, 1024, 2048, 4096] {
        ctx.check()?;
        let (Some((lo, hi)), Some((bottom, top))) =
            (bounds(ctx, cache, a, bits)?, bounds(ctx, cache, b, bits)?)
        else {
            continue;
        };
        let (ordering, left, right) = if hi < bottom {
            (Ordering::Less, hi, bottom)
        } else if top < lo {
            (Ordering::Greater, top, lo)
        } else {
            continue;
        };
        return Ok(Some((ordering, Some((left, right)))));
    }
    Ok(None)
}

fn cuts(
    ctx: &Ctx<'_>,
    test: Expr,
    x: Expr,
    points: &mut Vec<Expr>,
    constraints: &mut Vec<Constraint>,
    cache: &mut Bounds,
) -> Result<bool, Error> {
    if let Some(parts) = build::builtin_arguments(ctx, test, F::And)? {
        for &part in parts {
            if !cuts(ctx, part, x, points, constraints, cache)? {
                return Ok(false);
            }
        }
        return Ok(true);
    }
    let NodeView::Call {
        function,
        arguments: [l, r],
    } = ctx.view(test)?
    else {
        return Ok(false);
    };
    if ![
        F::Less,
        F::LessOrEqual,
        F::Greater,
        F::GreaterOrEqual,
        F::NotEqual,
        F::Equal,
    ]
    .iter()
    .any(|f| f.id() == function)
    {
        return Ok(false);
    }
    let (mut left, mut right, mut test) = (*l, *r, test);
    // The real exponential is strictly increasing. Erase it only when
    // both arguments are proved real and the reduction cannot cancel poles.
    if let Some(&[a]) = build::builtin_arguments(ctx, left, F::Exp)?
        && let Some(&[b]) = build::builtin_arguments(ctx, right, F::Exp)?
        && ctx
            .facts(a)?
            .domain
            .standard
            .contains(StandardDomain::REALS)
        && ctx
            .facts(b)?
            .domain
            .standard
            .contains(StandardDomain::REALS)
        && verin_core_functions::generator_guards(ctx, &[a, b], &[])?.is_empty()
    {
        (left, right) = (a, b);
        test = ctx.construct(function, &[left, right])?;
    }
    if let Some(comparison) = crate::magnitude::Comparison::read(ctx, left, right)?
        && let Some((a, b)) = comparison.squares(ctx, &[])?
    {
        (left, right) = (a, b);
        test = ctx.construct(function, &[left, right])?;
    }
    let difference = build::subtract(ctx, left, right)?;
    if matches!(ctx.view(difference)?, NodeView::Guarded { .. }) {
        return Ok(false);
    }
    let mut poles = Vec::new();
    let (numerator, polynomial) = if let Some(p) = polynomial::read(ctx, difference, &[x])? {
        (difference, p)
    } else {
        let fraction = polynomial::fraction(ctx, difference)?;
        let Some(p) = polynomial::read(ctx, fraction.numerator, &[x])? else {
            return Ok(false);
        };
        let mut exclusions = vec![fraction.denominator];
        for guard in fraction.guards {
            let Some(&[left, right]) = build::builtin_arguments(ctx, guard, F::NotEqual)? else {
                return Ok(false);
            };
            exclusions.push(build::subtract(ctx, left, right)?);
        }
        for pole in exclusions {
            let Some(p) = polynomial::read(ctx, pole, &[x])? else {
                return Ok(false);
            };
            if p.terms.is_empty() {
                return Ok(false);
            }
            let Some(roots) = real_roots(ctx, pole, x, &p)? else {
                return Ok(false);
            };
            poles.extend(roots);
        }
        (fraction.numerator, p)
    };
    let Some(roots) = real_roots(ctx, numerator, x, &polynomial)? else {
        return Ok(false);
    };
    for &cut in roots.iter().chain(&poles) {
        if !insert_cut(ctx, points, cut, cache)? {
            return Ok(false);
        }
    }
    constraints.push(Constraint {
        test,
        roots,
        poles,
        includes_zeros: [F::LessOrEqual, F::GreaterOrEqual, F::Equal]
            .iter()
            .any(|f| f.id() == function),
    });
    Ok(true)
}

fn real_roots(
    ctx: &Ctx<'_>,
    expression: Expr,
    variable: Expr,
    polynomial: &polynomial::Polynomial,
) -> Result<Option<Vec<Expr>>, Error> {
    if !polynomial.is_rational(ctx)? {
        return Ok(None);
    }
    let roots = match polynomial.total_degree() {
        0 => Vec::new(),
        1 => vec![build::divide(
            ctx,
            build::negate(ctx, polynomial.coefficient(ctx, &[0])?)?,
            polynomial.coefficient(ctx, &[1])?,
        )?],
        _ => match build::operation_list(
            ctx,
            "real_roots",
            &[Value::Expr(expression), Value::Expr(variable)],
        ) {
            Ok(roots) => roots,
            Err(error) if error.kind == ErrorKind::PrecisionNotReached => return Ok(None),
            Err(error) => return Err(error),
        },
    };
    Ok(Some(roots))
}

fn insert_cut(
    ctx: &Ctx<'_>,
    points: &mut Vec<Expr>,
    cut: Expr,
    cache: &mut Bounds,
) -> Result<bool, Error> {
    ctx.check()?;
    let (mut lo, mut hi) = (0, points.len());
    while lo < hi {
        let mid = (lo + hi) / 2;
        match separate(ctx, cache, points[mid], cut)? {
            Some((Ordering::Less, _)) => lo = mid + 1,
            Some((_, _)) => hi = mid,
            None => return Ok(false),
        }
    }
    if points.get(lo) != Some(&cut) {
        points.insert(lo, cut);
    }
    Ok(true)
}

pub(crate) fn restrict(
    ctx: &Ctx<'_>,
    element: Expr,
    free: &[Expr],
    test: Expr,
    next: &mut u32,
) -> Result<Option<Expr>, Error> {
    let [x] = free else { return Ok(None) };
    match domain::of(ctx, *x)? {
        domain::Domain::Reals => {}
        domain::Domain::Other(set) if build::is_call(ctx, set, "Integers")? => {
            return crate::integer_window::restrict(ctx, element, *x, test);
        }
        _ => return Ok(None),
    }
    const MAX_MAGNITUDE_SPLITS: u8 = 15;
    let mut splits = MAX_MAGNITUDE_SPLITS;
    restrict_real(ctx, element, *x, test, next, &mut splits)
}

fn restrict_real(
    ctx: &Ctx<'_>,
    element: Expr,
    x: Expr,
    test: Expr,
    next: &mut u32,
    splits: &mut u8,
) -> Result<Option<Expr>, Error> {
    let mut points = Vec::new();
    let mut constraints = Vec::new();
    let mut cache = Bounds::new();
    if !cuts(ctx, test, x, &mut points, &mut constraints, &mut cache)? {
        let Some(remains) = splits.checked_sub(1) else {
            return Ok(None);
        };
        let Some((magnitude, argument)) = magnitude::innermost(ctx, test, x, &mut 256)? else {
            return Ok(None);
        };
        *splits = remains;
        let zero = build::integer(ctx, 0)?;
        let mut sets = Vec::new();
        for (order, replacement) in [
            (F::GreaterOrEqual, argument),
            (F::Less, build::negate(ctx, argument)?),
        ] {
            let cut = ctx.construct_builtin(order, &[argument, zero])?;
            let rewritten =
                verin_rewriting::substitute_exact(ctx, test, &[(magnitude, replacement)])?;
            let Some(qualification) = build::qualification(ctx, &[cut, rewritten])? else {
                continue;
            };
            if build::is_builtin(ctx, qualification, F::True)? {
                sets.push(value::image_set(ctx, element, &[x])?);
            } else if let Some(set) = restrict_real(ctx, element, x, qualification, next, splits)? {
                sets.push(set);
            } else {
                return Ok(None);
            }
        }
        return value::union(ctx, &sets).map(Some);
    }
    let one = build::integer(ctx, 1)?;
    let mut included = vec![true; 2 * points.len() + 1];
    for i in 0..=points.len() {
        ctx.check()?;
        let t = if points.is_empty() {
            one
        } else if i == 0 {
            let Some((lo, _)) = bounds(ctx, &mut cache, points[0], 32)? else {
                return Ok(None);
            };
            build::subtract(ctx, ctx.rational(lo)?, one)?
        } else if i == points.len() {
            let Some((_, hi)) = bounds(ctx, &mut cache, points[i - 1], 32)? else {
                return Ok(None);
            };
            ctx.add(ctx.rational(hi)?, one)?
        } else {
            let Some((Ordering::Less, Some((lo, hi)))) =
                separate(ctx, &mut cache, points[i - 1], points[i])?
            else {
                return Ok(None);
            };
            let mid = ctx.add(ctx.rational(lo)?, ctx.rational(hi)?)?;
            build::divide(ctx, mid, build::integer(ctx, 2)?)?
        };
        for constraint in &constraints {
            let Some(at) = build::substitute(ctx, constraint.test, &[(x, t)])? else {
                return Ok(None);
            };
            let holds = match build::decide(ctx, at)? {
                Truth::True => true,
                Truth::False => false,
                _ => return Ok(None),
            };
            included[2 * i] &= holds;
            if let Some(cut) = points.get(i) {
                // A pole is never admitted, even when the numerator also
                // vanishes. At a regular endpoint not introduced by this
                // constraint, continuity gives the sign on its left.
                included[2 * i + 1] &= if constraint.poles.contains(cut) {
                    false
                } else if constraint.roots.contains(cut) {
                    constraint.includes_zeros
                } else {
                    holds
                };
            }
        }
    }
    let mut sets = vec![];
    let mut i = 0;
    while i < included.len() {
        if !included[i] {
            i += 1;
            continue;
        }
        let start = i;
        while i < included.len() && included[i] {
            i += 1
        }
        let end = i - 1;
        if start == end && start % 2 == 1 {
            let Some(point) = build::substitute(ctx, element, &[(x, points[start / 2])])? else {
                return Ok(None);
            };
            sets.push(value::finite_set(ctx, &[point])?);
            continue;
        }
        let left = if start == 0 {
            ctx.construct_builtin(F::NegativeInfinity, &[])?
        } else {
            points[(start - 1) / 2]
        };
        let right = if end / 2 == points.len() {
            ctx.construct_builtin(F::Infinity, &[])?
        } else {
            points[end / 2]
        };
        let interval = build::call(
            ctx,
            "Interval",
            &[
                left,
                right,
                build::truth(ctx, start % 2 == 0)?,
                build::truth(ctx, end % 2 == 0)?,
            ],
        )?;
        let variable = ctx.fresh_symbol(
            *next,
            SymbolOptions {
                domain: Some(interval),
                ..Default::default()
            },
        )?;
        *next += 1;
        let Some(body) = build::substitute(ctx, element, &[(x, variable)])? else {
            return Ok(None);
        };
        sets.push(value::image_set(ctx, body, &[variable])?);
    }
    Ok(Some(value::union(ctx, &sets)?))
}

//! The `root_isolation` certificate, with Sturm intervals or contractive rectangles.
//!
//! Payload (format version 2, see `verin-algebraic-numbers`'
//! `certificates`): `[p, selection, tuple(values...), order, factor..., input, variable]`.
//! Each step below is exact, so together they prove the claim:
//!
//! 1. `Π q^m = p` with every `q` square-free and the `q` pairwise coprime:
//!    the roots of `p` are the roots of the `q`, each of multiplicity `m`.
//! 2. Each box holds exactly one root of its `q` (Sturm's count on a real
//!    interval whose ends are not roots, an exact rational root, or a
//!    contraction on a box off the real axis).
//! 3. Consecutive roots in `order` are in strict root order by their
//!    boxes alone (separated real ranges, or a conjugate pair), so the
//!    `Σ deg q` entries are distinct: every root of every `q` appears once,
//!    and each `q`'s boxes are in its own root order.
//! 4. Each value is the root it stands for: a root node of that factor and
//!    index, or a value whose guaranteed enclosure lies in the root's box
//!    and that `q` sends to zero exactly (by algebraic reduction).
//!
//! Overlapping projections are resolved by `ties`, not assumed equal.

use verin_arithmetic::{Integer, Rational};
use verin_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, EvidenceLevel, Expr, IdMap, NodeView};
use verin_polynomials::{ComplexBox as RationalBox, IntegerPolynomial};

use super::super::evaluate::{Evaluation, Evaluator};
use super::internal;
use super::reading::{lower, number, read_lambda, read_polynomial, upper};
use crate::core::isolation::Interval;

/// Precisions tried when enclosing a value inside a root's box.
const PRECISIONS: [u64; 3] = [64, 128, 256];

struct Factor {
    lambda: Expr,
    polynomial: IntegerPolynomial,
    multiplicity: usize,
    /// One box per root, in root order; real ones have `0..0` imaginary.
    boxes: Vec<RationalBox>,
}

pub(crate) fn check_isolation_payload(
    ctx: &Ctx<'_>,
    payload: &[Expr],
) -> Result<EvidenceLevel, Error> {
    match check(ctx, payload)? {
        Some(Checked::Validated(level)) => Ok(level),
        Some(Checked::Undecided) => Ok(EvidenceLevel::Inconclusive),
        None => Ok(EvidenceLevel::Failed),
    }
}

enum Checked {
    Undecided,
    Validated(EvidenceLevel),
}

/// Every witness must pass, even for shapes where only the independent
/// Lean proof can establish the result. A declined check is not enough.
pub(crate) fn isolation_replay_ready(ctx: &Ctx<'_>, payload: &[Expr]) -> Result<bool, Error> {
    Ok(matches!(check(ctx, payload)?, Some(Checked::Validated(_))))
}

/// `None` when the payload is malformed or a part of it is false.
fn check(ctx: &Ctx<'_>, payload: &[Expr]) -> Result<Option<Checked>, Error> {
    let run = ctx.run();
    let &[
        whole,
        selection,
        values,
        order,
        ref factors @ ..,
        input,
        variable,
    ] = payload
    else {
        return Ok(None);
    };
    let Some(polynomial) = read_lambda(ctx, whole)? else {
        return Ok(None);
    };
    // Compare with an independent reading of the actual partial expression.
    // Expansion into a polynomial must not discard a pole or choose another symbol.
    if !matches!(ctx.view(variable)?, NodeView::Symbol(_))
        || read_polynomial(ctx, input, variable)?.as_ref() != Some(&polynomial)
    {
        return Ok(None);
    }
    let mut parsed = Vec::with_capacity(factors.len());
    for &factor in factors {
        let Some(factor) = read_factor(ctx, factor)? else {
            return Ok(None);
        };
        parsed.push(factor);
    }
    // Degree budget also bounds the multiplicity expansion of hostile
    // certificates. No polynomial multiplication is needed to check it.
    let degree = parsed.iter().try_fold(0usize, |n, f| {
        n.checked_add(f.boxes.len().checked_mul(f.multiplicity)?)
    });
    if degree.is_none() || degree != polynomial.degree() {
        return Ok(None);
    }
    // 3. The order of the distinct roots.
    let Some(order) = read_order(ctx, order, &parsed)? else {
        return Ok(None);
    };
    // Local indices must increase even across intervening factors.
    let mut next = vec![0; parsed.len()];
    for &(factor, index) in &order {
        if next[factor] != index {
            return Ok(None);
        }
        next[factor] += 1;
    }
    let factors = parsed
        .iter()
        .map(|f| (&f.polynomial, f.multiplicity))
        .collect::<Vec<_>>();
    let proved = if order.iter().all(|&(f, i)| is_real(&parsed[f].boxes[i])) {
        let rows = order
            .iter()
            .map(|&(f, i)| (&parsed[f].polynomial, interval(&parsed[f].boxes[i])))
            .collect();
        super::real::check(ctx, &polynomial, &factors, rows)?
    } else {
        super::real::distinct_count(ctx, &polynomial, &factors)? == Some(order.len())
            && complex_layout(ctx, &parsed, &order)?
    };
    if !proved {
        // Legacy diagnostics may reject malformed payloads but never
        // authorize a proof, even when the winding/tie checks succeed.
        // 1. The factorization.
        let mut product = IntegerPolynomial::new(vec![Integer::ONE]);
        for factor in &parsed {
            for _ in 0..factor.multiplicity {
                product = product.multiply(&factor.polynomial, run)?;
            }
        }
        if product != polynomial {
            return Ok(None);
        }
        for (position, factor) in parsed.iter().enumerate() {
            let slope = factor.polynomial.derivative(run)?;
            if !coprime(&factor.polynomial, &slope, ctx)? {
                return Ok(None);
            }
            for other in &parsed[..position] {
                if !coprime(&factor.polynomial, &other.polynomial, ctx)? {
                    return Ok(None);
                }
            }
        }
        // 2. One root per box.
        for factor in &parsed {
            for area in &factor.boxes {
                match one_root(&factor.polynomial, area, ctx)? {
                    Some(true) => {}
                    Some(false) => return Ok(None),
                    None => return Ok(Some(Checked::Undecided)),
                }
            }
        }
        for pair in order.windows(2) {
            let (first, second) = (&parsed[pair[0].0], &parsed[pair[1].0]);
            let first_box = &first.boxes[pair[0].1];
            let second_box = &second.boxes[pair[1].1];
            match before(first_box, second_box, pair[0].0 == pair[1].0) {
                None if !is_real(first_box) && !is_real(second_box) => {
                    // Cross-pair transition: last (positive) member to first
                    // (negative) member, with strictly increasing magnitude.
                    if !super::ties::transition(
                        ctx,
                        &first.polynomial,
                        first_box,
                        &second.polynomial,
                        second_box,
                    )? {
                        return Ok(Some(Checked::Undecided));
                    }
                }
                Some(true) => {}
                Some(false) => return Ok(None),
                None => return Ok(Some(Checked::Undecided)),
            }
        }
    }
    // 4. The values.
    let mut expanded = Vec::new();
    for &(factor, index) in &order {
        for _ in 0..parsed[factor].multiplicity {
            expanded.push((factor, index));
        }
    }
    let targets: Vec<(usize, usize)> = match ctx.view(selection)? {
        NodeView::Integer(value) => match value.to_i64() {
            Some(-1) => expanded,
            Some(-2) => expanded
                .into_iter()
                .filter(|&(factor, index)| is_real(&parsed[factor].boxes[index]))
                .collect(),
            Some(index) if index >= 0 && (index as usize) < expanded.len() => {
                vec![expanded[index as usize]]
            }
            _ => return Ok(None),
        },
        _ => return Ok(None),
    };
    let Some(values) = tuple_items(ctx, values)? else {
        return Ok(None);
    };
    if values.len() != targets.len() {
        return Ok(None);
    }
    let mut exact = proved;
    // Multiplicities repeat the very same claim. A different expression
    // or a different position still needs its own identification proof.
    let mut last_proved = None;
    for (&value, &(factor, index)) in values.iter().zip(&targets) {
        if exact {
            let key = (value, factor, index);
            if last_proved == Some(key) {
                continue;
            }
            let f = &parsed[factor];
            if matches!(ctx.view(value)?,NodeView::Call{function,arguments:&[l,k]} if Some(function)==ctx.registry().function("root") && l==f.lambda && small(ctx,k)?==Some(index as i64))
                || if is_real(&f.boxes[index]) {
                    super::tower::identifies(ctx, value, &f.polynomial, &interval(&f.boxes[index]))?
                } else {
                    super::tower::identifies_complex(ctx, value, &f.polynomial, &f.boxes[index])?
                }
            {
                last_proved = Some(key);
                continue;
            }
            exact = false;
        }
        match stands_for(ctx, value, &parsed[factor], index)? {
            Some(true) => {}
            Some(false) => return Ok(None),
            None => return Ok(Some(Checked::Undecided)),
        }
    }
    Ok(Some(Checked::Validated(if exact {
        EvidenceLevel::VerinProved
    } else {
        EvidenceLevel::Inconclusive
    })))
}
// Each factor has exactly its degree many disjoint inner regions, and
// each inner region misses every other closed rectangle. Once there is a
// root in each, degree gives uniqueness even on the original boundary.
fn factor_layout(
    ctx: &Ctx<'_>,
    p: &IntegerPolynomial,
    boxes: &[RationalBox],
) -> Result<bool, Error> {
    for (i, a) in boxes.iter().enumerate() {
        for b in &boxes[..i] {
            let apart = if is_real(a) && is_real(b) {
                // A Sturm interval excludes endpoints. A point is closed.
                let (a, b) = if a.real_lower <= b.real_lower {
                    (a, b)
                } else {
                    (b, a)
                };
                a.real_upper <= b.real_lower && !(is_point(a) && is_point(b) && a == b)
            } else {
                [
                    (&a.real_upper, &b.real_lower),
                    (&b.real_upper, &a.real_lower),
                    (&a.imaginary_upper, &b.imaginary_lower),
                    (&b.imaginary_upper, &a.imaginary_lower),
                ]
                .into_iter()
                .any(|(hi, lo)| hi <= lo)
            };
            if !apart {
                return Ok(false);
            }
        }
        if is_real(a) {
            if !super::real::singleton(ctx, p, &interval(a))? {
                return Ok(false);
            }
        } else if !boxes[..i].iter().any(|b| a == &b.conjugate())
            && super::complex::singleton(ctx, p, a)?.is_none()
        {
            return Ok(false);
        }
    }
    Ok(true)
}

fn ordered_pair(
    ctx: &Ctx<'_>,
    p: &IntegerPolynomial,
    a: &RationalBox,
    q: &IntegerPolynomial,
    b: &RationalBox,
    same_factor: bool,
) -> Result<bool, Error> {
    match before(a, b, same_factor) {
        Some(ordered) => Ok(ordered),
        None if !is_real(a) && !is_real(b) => super::ties::transition(ctx, p, a, q, b),
        None => Ok(false),
    }
}

fn complex_layout(
    ctx: &Ctx<'_>,
    factors: &[Factor],
    order: &[(usize, usize)],
) -> Result<bool, Error> {
    for f in factors {
        if !factor_layout(ctx, &f.polynomial, &f.boxes)? {
            return Ok(false);
        }
    }
    for pair in order.windows(2) {
        let (f, g) = (&factors[pair[0].0], &factors[pair[1].0]);
        let (a, b) = (&f.boxes[pair[0].1], &g.boxes[pair[1].1]);
        if !ordered_pair(
            ctx,
            &f.polynomial,
            a,
            &g.polynomial,
            b,
            pair[0].0 == pair[1].0,
        )? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Certify an indexed node using *all* boxes of its defining polynomial.
/// The location chosen by the search carries no evidence of its index.
pub(super) fn indexed(
    ctx: &Ctx<'_>,
    q: &IntegerPolynomial,
    index: usize,
) -> Result<Option<RationalBox>, Error> {
    if q.degree().is_none_or(|n| index >= n) {
        return Ok(None);
    }
    Ok(indexed_layout(ctx, q)?.and_then(|b| b.into_iter().nth(index)))
}

pub(crate) fn indexed_layout(
    ctx: &Ctx<'_>,
    q: &IntegerPolynomial,
) -> Result<Option<Vec<RationalBox>>, Error> {
    use crate::checkers::solutions::witness::proposal;
    if !matches!(q.degree(), Some(1..=48))
        || super::real::distinct_count(ctx, q, &[(q, 1)])? != q.degree()
    {
        return Ok(None);
    }
    let Some(areas) = proposal(q.isolate_roots(ctx.run()))? else {
        return Ok(None);
    };
    if q.degree() != Some(areas.len()) {
        return Ok(None);
    }
    let boxes = areas
        .real
        .into_iter()
        .map(|a| RationalBox {
            real_lower: a.lower,
            real_upper: a.upper,
            imaginary_lower: Rational::ZERO,
            imaginary_upper: Rational::ZERO,
        })
        .chain(areas.complex)
        .collect::<Vec<_>>();
    if !factor_layout(ctx, q, &boxes)? {
        return Ok(None);
    }
    for pair in boxes.windows(2) {
        if !ordered_pair(ctx, q, &pair[0], q, &pair[1], true)? {
            return Ok(None);
        }
    }
    Ok(Some(boxes))
}

fn interval(a: &RationalBox) -> Interval {
    Interval {
        lo: a.real_lower.clone(),
        hi: a.real_upper.clone(),
    }
}

fn tuple_items(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Vec<Expr>>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Tuple.id() => Some(arguments.to_vec()),
        _ => None,
    })
}

fn small(ctx: &Ctx<'_>, e: Expr) -> Result<Option<i64>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(value) => value.to_i64(),
        _ => None,
    })
}

fn read_factor(ctx: &Ctx<'_>, factor: Expr) -> Result<Option<Factor>, Error> {
    let Some(items) = tuple_items(ctx, factor)? else {
        return Ok(None);
    };
    let [lambda, multiplicity, boxes @ ..] = items.as_slice() else {
        return Ok(None);
    };
    let (Some(polynomial), Some(multiplicity)) =
        (read_lambda(ctx, *lambda)?, small(ctx, *multiplicity)?)
    else {
        return Ok(None);
    };
    if multiplicity < 1 || polynomial.degree() != Some(boxes.len()) || boxes.is_empty() {
        return Ok(None);
    }
    let mut decoded = Vec::with_capacity(boxes.len());
    for &area in boxes {
        let Some(parts) = tuple_items(ctx, area)? else {
            return Ok(None);
        };
        let mut numbers = Vec::with_capacity(parts.len());
        for part in parts {
            match number(ctx, part)? {
                Some(value) => numbers.push(value),
                None => return Ok(None),
            }
        }
        decoded.push(match numbers.as_slice() {
            [lower, upper] => RationalBox {
                real_lower: lower.clone(),
                real_upper: upper.clone(),
                imaginary_lower: Rational::ZERO,
                imaginary_upper: Rational::ZERO,
            },
            [real_lower, real_upper, imaginary_lower, imaginary_upper] => RationalBox {
                real_lower: real_lower.clone(),
                real_upper: real_upper.clone(),
                imaginary_lower: imaginary_lower.clone(),
                imaginary_upper: imaginary_upper.clone(),
            },
            _ => return Ok(None),
        });
    }
    Ok(Some(Factor {
        lambda: *lambda,
        polynomial,
        multiplicity: multiplicity as usize,
        boxes: decoded,
    }))
}

/// The `(factor, index)` pairs: `Σ deg q` of them, each index in range.
fn read_order(
    ctx: &Ctx<'_>,
    order: Expr,
    factors: &[Factor],
) -> Result<Option<Vec<(usize, usize)>>, Error> {
    let Some(items) = tuple_items(ctx, order)? else {
        return Ok(None);
    };
    let total: usize = factors.iter().map(|factor| factor.boxes.len()).sum();
    if items.len() != total {
        return Ok(None);
    }
    let mut pairs = Vec::with_capacity(items.len());
    for item in items {
        let Some(pair) = tuple_items(ctx, item)? else {
            return Ok(None);
        };
        let [factor, index] = pair.as_slice() else {
            return Ok(None);
        };
        let (Some(factor), Some(index)) = (small(ctx, *factor)?, small(ctx, *index)?) else {
            return Ok(None);
        };
        let valid = factor >= 0
            && (factor as usize) < factors.len()
            && index >= 0
            && (index as usize) < factors[factor as usize].boxes.len();
        if !valid {
            return Ok(None);
        }
        pairs.push((factor as usize, index as usize));
    }
    Ok(Some(pairs))
}

fn coprime(a: &IntegerPolynomial, b: &IntegerPolynomial, ctx: &Ctx<'_>) -> Result<bool, Error> {
    let (common, _, _) = a.gcd(b, ctx.run()).map_err(internal)?;
    Ok(common.degree().unwrap_or(0) == 0)
}

fn is_real(area: &RationalBox) -> bool {
    area.imaginary_lower.is_zero() && area.imaginary_upper.is_zero()
}

fn is_point(area: &RationalBox) -> bool {
    is_real(area) && area.real_lower == area.real_upper
}

/// Whether the box holds exactly one root of the square-free `polynomial`;
/// `None` when a count is undefined (a root on the boundary).
/// The two box implications are Verin.Rules.realRootIsolationCertificate
/// and Verin.Rules.complexRootIsolationCertificate. The other payload checks
/// (factorization, order and value identification) remain independent.
fn one_root(
    polynomial: &IntegerPolynomial,
    area: &RationalBox,
    ctx: &Ctx<'_>,
) -> Result<Option<bool>, Error> {
    let run = ctx.run();
    if is_point(area) {
        return Ok(Some(
            polynomial
                .sign_at(&area.real_lower, run)
                .map_err(internal)?
                == 0,
        ));
    }
    if area.real_lower >= area.real_upper {
        return Ok(Some(false));
    }
    let count = if is_real(area) {
        polynomial
            .real_root_count(Some(&area.real_lower), Some(&area.real_upper), run)
            .map_err(internal)?
    } else {
        let off_axis =
            area.imaginary_lower > Rational::ZERO || area.imaginary_upper < Rational::ZERO;
        if !off_axis || area.imaginary_lower >= area.imaginary_upper {
            return Ok(Some(false));
        }
        polynomial.complex_root_count(area, run).map_err(internal)?
    };
    Ok(count.map(|count| count == 1))
}

/// Whether the root in `first` comes strictly before the root in
/// `second` in root order, from the boxes alone (each holds one root and,
/// unless a single point, no root on its boundary). `None`: the boxes do
/// not show it either way.
fn before(first: &RationalBox, second: &RationalBox, same_factor: bool) -> Option<bool> {
    match (is_real(first), is_real(second)) {
        (true, false) => Some(true),
        (false, true) => Some(false),
        (true, true) => {
            if first.real_upper <= second.real_lower
                && !(is_point(first) && is_point(second) && first == second)
            {
                Some(true)
            } else if second.real_upper <= first.real_lower {
                Some(false)
            } else {
                None
            }
        }
        (false, false) => {
            if first.real_upper <= second.real_lower {
                return Some(true);
            }
            if second.real_upper <= first.real_lower {
                return Some(false);
            }
            // A conjugate pair: equal real parts, negative imaginary first.
            let conjugate = same_factor
                && first.real_lower == second.real_lower
                && first.real_upper == second.real_upper
                && first.imaginary_lower == second.imaginary_upper.negate()
                && first.imaginary_upper == second.imaginary_lower.negate();
            if conjugate {
                return Some(first.imaginary_upper < Rational::ZERO);
            }
            None
        }
    }
}

/// Whether `value` is the root of `factor` at `index`: `None` when
/// neither shown nor refuted.
fn stands_for(
    ctx: &Ctx<'_>,
    value: Expr,
    factor: &Factor,
    index: usize,
) -> Result<Option<bool>, Error> {
    let run = ctx.run();
    let area = &factor.boxes[index];
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(value)?
        && Some(function) == ctx.registry().function("root")
        && arguments.len() == 2
        && arguments[0] == factor.lambda
    {
        return Ok(small(ctx, arguments[1])?.map(|found| found == index as i64));
    }
    if let Some(exact) = number(ctx, value)? {
        if !is_real(area) || exact < area.real_lower || area.real_upper < exact {
            return Ok(Some(false));
        }
        let sign = factor.polynomial.sign_at(&exact, run).map_err(internal)?;
        return Ok(Some(sign == 0));
    }
    match enclosed(ctx, value, area)? {
        Some(true) => {}
        Some(false) => return Ok(Some(false)),
        None => return Ok(None),
    }
    if !vanishes(ctx, &factor.polynomial, value)? {
        return Ok(None);
    }
    Ok(Some(true))
}

/// Whether a guaranteed box of `value` lies inside `area` (so exactly
/// real when `area` is a real interval) at one of the precisions: `false`
/// once one lies outside it, `None` when neither is shown.
fn enclosed(ctx: &Ctx<'_>, value: Expr, area: &RationalBox) -> Result<Option<bool>, Error> {
    let point = IdMap::default();
    for precision in PRECISIONS {
        let mut evaluator = Evaluator::new(ctx, &point, Some(precision), 0);
        let found = match evaluator.value(value)? {
            Evaluation::Value(exact) => RationalBox {
                real_lower: exact.real.clone(),
                real_upper: exact.real.clone(),
                imaginary_lower: exact.imaginary.clone(),
                imaginary_upper: exact.imaginary,
            },
            Evaluation::Approximate(found) => RationalBox {
                real_lower: lower(&found.real, ctx.run())?,
                real_upper: upper(&found.real, ctx.run())?,
                imaginary_lower: lower(&found.imaginary, ctx.run())?,
                imaginary_upper: upper(&found.imaginary, ctx.run())?,
            },
            _ => return Ok(None),
        };
        let outside = found.real_upper < area.real_lower
            || area.real_upper < found.real_lower
            || found.imaginary_upper < area.imaginary_lower
            || area.imaginary_upper < found.imaginary_lower;
        if outside {
            return Ok(Some(false));
        }
        let inside = area.real_lower <= found.real_lower
            && found.real_upper <= area.real_upper
            && area.imaginary_lower <= found.imaginary_lower
            && found.imaginary_upper <= area.imaginary_upper;
        if inside {
            return Ok(Some(true));
        }
    }
    Ok(None)
}

/// Whether `polynomial(value)` reduces independently to exactly zero.
fn vanishes(ctx: &Ctx<'_>, polynomial: &IntegerPolynomial, value: Expr) -> Result<bool, Error> {
    // The quotient reader handles a radical directly. Avoid building and
    // expanding a symbolic DAG for p(value) when Horner reduction decides it.
    match super::quotient::vanishes(ctx, value, polynomial) {
        Ok(true) => return Ok(true),
        Ok(false) => {}
        Err(e)
            if matches!(
                e.kind,
                ErrorKind::InvalidArgument { .. } | ErrorKind::SolutionNotFound
            ) => {}
        Err(e) => return Err(e),
    }
    Ok(false)
}

//! Sample points: deterministic pseudo-random complex rationals, drawn from
//! each symbol's domain and sign facts, seeded by the content of what is
//! checked so results are identical on every run and thread count.

use verin_arithmetic::{Integer, Rational};
use verin_kernel::{
    Ctx, Error, Expr, IdHasher, IdMap, IdSet, NodeView, StandardDomain, SymbolId, Truth,
};

use super::evaluate::{Evaluation, Evaluator};
use super::gaussian::Gaussian;
use super::truth::satisfies;

/// The box precision at which a sampled value is compared with the ends of
/// its symbol's interval.
const INTERVAL_PRECISION: u64 = 64;
/// Candidates tried for one symbol; from the middle one on, they are placed
/// inside the symbol's interval.
const CANDIDATES: usize = 32;

/// The arguments of the `Interval` in which `symbol` is declared, if any:
/// the one kind of domain whose members the symbol's facts do not describe
/// completely.
fn declared_interval(ctx: &Ctx<'_>, symbol: Expr) -> Result<Option<[Expr; 4]>, Error> {
    match ctx.facts(symbol)?.domain.custom {
        Some(set) => interval(ctx, set),
        None => Ok(None),
    }
}

/// The arguments of `set` if it is an `Interval`.
pub(super) fn interval(ctx: &Ctx<'_>, set: Expr) -> Result<Option<[Expr; 4]>, Error> {
    Ok(match ctx.view(set)? {
        NodeView::Call {
            function,
            arguments,
        } if Some(function) == ctx.registry().function("Interval") => {
            <[Expr; 4]>::try_from(arguments).ok()
        }
        _ => None,
    })
}

/// `symbols` with the symbols in the ends of their intervals (and so on),
/// in canonical order: a point must place each symbol between its ends.
pub(crate) fn with_interval_ends(
    ctx: &Ctx<'_>,
    mut found: Vec<(SymbolId, Expr)>,
) -> Result<Vec<(SymbolId, Expr)>, Error> {
    let mut next = 0;
    while let Some(&(_, symbol)) = found.get(next) {
        next += 1;
        if let Some([lower, upper, ..]) = declared_interval(ctx, symbol)? {
            for end in symbols(ctx, &[lower, upper])? {
                if !found.contains(&end) {
                    found.push(end);
                }
            }
        }
    }
    found.sort_by(|a, b| ctx.compare(a.1, b.1));
    Ok(found)
}

/// Moves a real `value` between the ends of an interval that are exact
/// numbers.
fn place(
    evaluator: &mut Evaluator<'_, '_>,
    [lower, upper, ..]: [Expr; 4],
    value: &Rational,
) -> Result<Rational, Error> {
    let run = evaluator.ctx.run();
    let exact = |end: Evaluation| match end {
        Evaluation::Value(end) if end.is_real() => Some(end.real),
        _ => None,
    };
    let (lower, upper) = (
        exact(evaluator.value(lower)?),
        exact(evaluator.value(upper)?),
    );
    let size = value.abs();
    Ok(match (lower, upper) {
        (Some(lower), Some(upper)) => {
            // size/(1 + size) lies in [0, 1).
            let part = size.multiply(&size.add(&Rational::ONE, run)?.reciprocal()?, run)?;
            lower.add(&upper.subtract(&lower, run)?.multiply(&part, run)?, run)?
        }
        (Some(lower), None) => lower.add(&size, run)?,
        (None, Some(upper)) => upper.subtract(&size, run)?,
        (None, None) => value.clone(),
    })
}

/// SplitMix64: tiny, fast, and good enough to spread sample points.
pub(crate) struct Sampler {
    state: u64,
}

impl Sampler {
    pub(crate) fn new(seed: u128) -> Sampler {
        Sampler {
            state: (seed as u64) ^ ((seed >> 64) as u64),
        }
    }

    fn next(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// Uniform in `low..=high`.
    fn between(&mut self, low: i64, high: i64) -> i64 {
        low + (self.next() % (high - low + 1) as u64) as i64
    }

    /// A small rational, sometimes a perfect square so that roots in the
    /// checked expressions evaluate exactly, and sometimes larger (beyond
    /// `2π`), so that wrong periodicity or branch-cut rules show.
    fn rational(&mut self, integral: bool, ctx: &Ctx<'_>) -> Result<Rational, Error> {
        let largest = if self.next().is_multiple_of(4) { 30 } else { 6 };
        let numerator = self.between(-largest, largest);
        let denominator = if integral { 1 } else { self.between(1, 4) };
        let (numerator, denominator) = if self.next().is_multiple_of(3) {
            (numerator * numerator.abs(), denominator * denominator)
        } else {
            (numerator, denominator)
        };
        Ok(Rational::new(
            Integer::from_i64(numerator),
            Integer::from_i64(denominator),
            ctx.run(),
        )?)
    }

    /// A value satisfying the symbol's facts and not outside its interval
    /// (as far as `known` decides the ends), or `None` if none was found.
    fn value(
        &mut self,
        ctx: &Ctx<'_>,
        symbol: Expr,
        known: &IdMap<SymbolId, Gaussian>,
    ) -> Result<Option<Gaussian>, Error> {
        let facts = ctx.facts(symbol)?;
        let domain = facts.domain.standard;
        let integral =
            domain.contains(StandardDomain::INTEGERS) || domain.contains(StandardDomain::NATURALS);
        let real = integral
            || domain.contains(StandardDomain::RATIONALS)
            || domain.contains(StandardDomain::REALS)
            || domain.contains(StandardDomain::EXTENDED_REALS);
        let mut interval = declared_interval(ctx, symbol)?.map(|ends| {
            let evaluator = Evaluator::new(ctx, known, Some(INTERVAL_PRECISION), 0);
            (evaluator, ends)
        });
        for candidate in 0..CANDIDATES {
            let mut value = Gaussian::real(self.rational(integral, ctx)?);
            // Two in three complex values are off the real line.
            if !real && !self.next().is_multiple_of(3) {
                value.imaginary = self.rational(false, ctx)?;
            }
            if let Some((evaluator, ends)) = &mut interval {
                if candidate >= CANDIDATES / 2 {
                    value.real = place(evaluator, *ends, &value.real)?;
                }
                if evaluator.within(&Evaluation::Value(value.clone()), *ends)? == Truth::False {
                    continue;
                }
            }
            if satisfies(&value, domain, facts.bits) != Some(false) {
                return Ok(Some(value));
            }
        }
        Ok(None)
    }

    /// One point for every scalar symbol, or `None` if some symbol's facts could
    /// not be met, or its value was not shown to lie in its interval: a
    /// claim is made only for members of the declared domains, so a point
    /// outside them refutes nothing.
    pub(crate) fn point(
        &mut self,
        ctx: &Ctx<'_>,
        symbols: &[(SymbolId, Expr)],
    ) -> Result<Option<IdMap<SymbolId, Gaussian>>, Error> {
        let mut point = IdMap::with_capacity_and_hasher(symbols.len(), IdHasher);
        for &(id, symbol) in symbols {
            // Numbers say nothing about matrices and vectors, for which
            // products need not commute: their values stay unknown.
            if ctx.facts(symbol)?.domain.shape.is_some() {
                continue;
            }
            match self.value(ctx, symbol, &point)? {
                Some(value) => point.insert(id, value),
                None => return Ok(None),
            };
        }
        // Again with every value known, for ends that hold symbols.
        Ok(in_intervals(ctx, symbols, &point)?.then_some(point))
    }
}

/// Whether each symbol's value was shown to lie in its interval.
fn in_intervals(
    ctx: &Ctx<'_>,
    symbols: &[(SymbolId, Expr)],
    point: &IdMap<SymbolId, Gaussian>,
) -> Result<bool, Error> {
    for &(id, symbol) in symbols {
        if let Some(ends) = declared_interval(ctx, symbol)?
            && let Some(value) = point.get(&id)
        {
            let member = Evaluation::Value(value.clone());
            let mut evaluator = Evaluator::new(ctx, point, Some(INTERVAL_PRECISION), 0);
            if evaluator.within(&member, ends)? != Truth::True {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Whether `point` is one that a [`Sampler`] may give.
pub(super) fn admits(
    ctx: &Ctx<'_>,
    symbols: &[(SymbolId, Expr)],
    point: &IdMap<SymbolId, Gaussian>,
) -> Result<bool, Error> {
    for &(id, symbol) in symbols {
        let Some(value) = point.get(&id) else {
            continue;
        };
        let facts = ctx.facts(symbol)?;
        if satisfies(value, facts.domain.standard, facts.bits) == Some(false) {
            return Ok(false);
        }
    }
    in_intervals(ctx, symbols, point)
}

/// Whether `roots` apply a declared function. Its samples are random
/// functions, so a claim about one is never decided by evaluating it, even
/// with no free symbols (B3 in docs/design/checker-extraction.md).
pub(crate) fn applies_declared_function(ctx: &Ctx<'_>, roots: &[Expr]) -> Result<bool, Error> {
    let mut seen = IdSet::default();
    let mut pending = roots.to_vec();
    while let Some(e) = pending.pop() {
        if !seen.insert(e) {
            continue;
        }
        match ctx.view(e)? {
            NodeView::Symbol(_) => {
                if super::undefined::is_function(ctx, e)? {
                    return Ok(true);
                }
            }
            NodeView::Call { arguments, .. } => pending.extend_from_slice(arguments),
            NodeView::Apply { head, arguments } => {
                pending.push(head);
                pending.extend_from_slice(arguments);
            }
            NodeView::Guarded { value, conditions } => {
                pending.push(value);
                pending.extend_from_slice(conditions);
            }
            NodeView::Lambda { body, .. } => pending.push(body),
            _ => {}
        }
    }
    Ok(false)
}

/// Every symbol in `roots`, in canonical order (so sampling depends only on
/// structure).
pub(crate) fn symbols(ctx: &Ctx<'_>, roots: &[Expr]) -> Result<Vec<(SymbolId, Expr)>, Error> {
    Ok(symbols_and_functions(ctx, roots)?.0)
}

/// [`symbols`], and whether `roots` apply a declared function (one walk).
pub(crate) fn symbols_and_functions(
    ctx: &Ctx<'_>,
    roots: &[Expr],
) -> Result<(Vec<(SymbolId, Expr)>, bool), Error> {
    let mut found = Vec::new();
    let mut functions = false;
    let mut seen = IdSet::default();
    let mut pending = roots.to_vec();
    while let Some(e) = pending.pop() {
        if !seen.insert(e) {
            continue;
        }
        match ctx.view(e)? {
            // Declared functions are sampled as polynomials, not values.
            NodeView::Symbol(id) => {
                if super::undefined::is_function(ctx, e)? {
                    functions = true;
                } else {
                    found.push((id, e));
                }
            }
            NodeView::Call { arguments, .. } => pending.extend_from_slice(arguments),
            NodeView::Apply { head, arguments } => {
                pending.push(head);
                pending.extend_from_slice(arguments);
            }
            NodeView::Guarded { value, conditions } => {
                pending.push(value);
                pending.extend_from_slice(conditions);
            }
            NodeView::Lambda { body, .. } => pending.push(body),
            _ => {}
        }
    }
    found.sort_by(|a, b| ctx.compare(a.1, b.1));
    Ok((found, functions))
}

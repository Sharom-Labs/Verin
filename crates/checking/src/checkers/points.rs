//! Sample points: deterministic pseudo-random complex rationals, drawn from
//! each symbol's domain and sign facts, seeded by the content of what is
//! checked so results are identical on every run and thread count.

use cedar_arithmetic::{Integer, Rational};
use cedar_kernel::{Ctx, Error, Expr, IdHasher, IdMap, IdSet, NodeView, StandardDomain, SymbolId};

use super::gaussian::Gaussian;
use super::truth::satisfies;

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

    /// A value satisfying the symbol's facts, or `None` if none was found.
    fn value(&mut self, ctx: &Ctx<'_>, symbol: Expr) -> Result<Option<Gaussian>, Error> {
        let facts = ctx.facts(symbol)?;
        let domain = facts.domain.standard;
        let integral =
            domain.contains(StandardDomain::INTEGERS) || domain.contains(StandardDomain::NATURALS);
        let real = integral
            || domain.contains(StandardDomain::RATIONALS)
            || domain.contains(StandardDomain::REALS);
        for _ in 0..32 {
            let mut value = Gaussian::real(self.rational(integral, ctx)?);
            // Two in three complex values are off the real line.
            if !real && !self.next().is_multiple_of(3) {
                value.imaginary = self.rational(false, ctx)?;
            }
            if satisfies(&value, domain, facts.bits) != Some(false) {
                return Ok(Some(value));
            }
        }
        Ok(None)
    }

    /// One point for every symbol, or `None` if some symbol's facts could
    /// not be met.
    pub(crate) fn point(
        &mut self,
        ctx: &Ctx<'_>,
        symbols: &[(SymbolId, Expr)],
    ) -> Result<Option<IdMap<SymbolId, Gaussian>>, Error> {
        let mut point = IdMap::with_capacity_and_hasher(symbols.len(), IdHasher);
        for &(id, symbol) in symbols {
            match self.value(ctx, symbol)? {
                Some(value) => point.insert(id, value),
                None => return Ok(None),
            };
        }
        Ok(Some(point))
    }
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

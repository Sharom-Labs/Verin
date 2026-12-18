//! Counting the operations an expression performs.
//!
//! The convention (see `docs/design/rewriting.md`): a sum of `n` terms is
//! `n - 1` additions (or subtractions), a product of `n` factors `n - 1`
//! multiplications (a coefficient `-1` is a negation, one operation), a
//! power is one operation (a reciprocal or a root included), and every
//! other call or application is one. Numbers, symbols, and containers
//! (`tuple`, `matrix`) are none; `hold` is the identity, none. A guarded
//! value counts its value only: guards say where it is defined, they are
//! not computed. Lambda bodies count; rules and placeholders do not (they
//! are patterns, not computations). Pending values are forced.
//!
//! By default every occurrence counts, as if the expression were written
//! out as a tree; `unique` counts each distinct node once, which is the
//! cost after lifting every repeated part. Both take one visit per
//! distinct node.

use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, IdMap, IdSet, Integer, NodeView};

use super::Heads;

/// The number of operations in `e`, per occurrence, or per distinct node
/// when `unique`.
pub fn operation_count(ctx: &Ctx<'_>, e: Expr, unique: bool) -> Result<Integer, Error> {
    let heads = Heads::of(ctx)?;
    if unique {
        return distinct(ctx, heads, e).map(Integer::from_u64);
    }
    let mut counter = Counter {
        ctx,
        heads,
        small: IdMap::default(),
        large: IdMap::default(),
        overflowed: false,
    };
    let small = counter.small(e)?;
    if !counter.overflowed {
        return Ok(Integer::from_u64(small));
    }
    counter.large(e)
}

/// The node's own operations and the children whose operations add to it.
fn own<'w>(ctx: &Ctx<'w>, heads: Heads, e: Expr) -> Result<(u64, Children<'w>), Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } => {
            let own = if arguments.is_empty()
                || heads.is_container(function)
                || heads.is_pattern(function)
                || function == BuiltinFunction::Hold.id()
            {
                0
            } else if function == BuiltinFunction::Add.id()
                || function == BuiltinFunction::Multiply.id()
            {
                arguments.len() as u64 - 1
            } else {
                1
            };
            let arguments = if heads.is_pattern(function) {
                &[][..]
            } else {
                arguments
            };
            (own, Children(None, arguments))
        }
        NodeView::Apply { head, arguments } => (1, Children(Some(head), arguments)),
        NodeView::Guarded { value, .. } => (0, Children(Some(value), &[])),
        NodeView::Lambda { body, .. } | NodeView::Operator { formula: body, .. } => {
            (0, Children(Some(body), &[]))
        }
        NodeView::Pending(_) => (0, Children(Some(ctx.force(e)?), &[])),
        NodeView::Integer(_)
        | NodeView::Rational(_)
        | NodeView::Symbol(_)
        | NodeView::Function(_)
        | NodeView::Slot(_) => (0, Children(None, &[])),
    })
}

/// A node's children for counting: an optional first one, then a slice.
#[derive(Clone, Copy)]
struct Children<'w>(Option<Expr>, &'w [Expr]);

impl Children<'_> {
    fn iter(self) -> impl Iterator<Item = Expr> {
        self.0.into_iter().chain(self.1.iter().copied())
    }
}

fn distinct(ctx: &Ctx<'_>, heads: Heads, root: Expr) -> Result<u64, Error> {
    let mut seen = IdSet::default();
    let mut stack = vec![root];
    let mut total = 0u64;
    while let Some(e) = stack.pop() {
        if !seen.insert(e) {
            continue;
        }
        if seen.len().is_multiple_of(1024) {
            ctx.check()?;
        }
        let (count, children) = own(ctx, heads, e)?;
        total += count;
        stack.extend(children.iter());
    }
    Ok(total)
}

struct Counter<'c, 'w> {
    ctx: &'c Ctx<'w>,
    heads: Heads,
    small: IdMap<Expr, u64>,
    large: IdMap<Expr, Integer>,
    overflowed: bool,
}

impl Counter<'_, '_> {
    /// The tree count in 64 bits; on overflow, sets `overflowed` and the
    /// caller recounts exactly.
    fn small(&mut self, e: Expr) -> Result<u64, Error> {
        if let Some(&count) = self.small.get(&e) {
            return Ok(count);
        }
        if self.small.len().is_multiple_of(1024) {
            self.ctx.check()?;
        }
        let (mut total, children) = own(self.ctx, self.heads, e)?;
        for child in children.iter() {
            let count = self.small(child)?;
            total = match total.checked_add(count) {
                Some(total) => total,
                None => {
                    self.overflowed = true;
                    u64::MAX
                }
            };
        }
        self.small.insert(e, total);
        Ok(total)
    }

    /// The tree count, exactly, for counts beyond 64 bits.
    fn large(&mut self, e: Expr) -> Result<Integer, Error> {
        if let Some(count) = self.large.get(&e) {
            return Ok(count.clone());
        }
        let (own, children) = own(self.ctx, self.heads, e)?;
        let mut total = Integer::from_u64(own);
        for child in children.iter() {
            total = total.add(&self.large(child)?);
        }
        self.large.insert(e, total.clone());
        Ok(total)
    }
}

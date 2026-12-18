//! The finite scalar interpretation shared by the algebraic checker and
//! the Lean adapter. A domain that merely contains finite numbers (such
//! as ExtendedReals) is not evidence that every member is finite.

use verin_kernel::{Ctx, Error, Expr, FactBits, IdMap, IdSet, NodeView, StandardDomain};

pub(crate) fn finite_symbol(ctx: &Ctx<'_>, symbol: Expr) -> Result<bool, Error> {
    let facts = ctx.stored_facts(symbol)?;
    Ok(facts.domain.standard.contains(StandardDomain::COMPLEXES)
        && facts.domain.shape.is_none()
        && facts.bits.contains(FactBits::SCALAR))
}

pub(crate) fn finite_symbols(ctx: &Ctx<'_>, roots: &[Expr]) -> Result<bool, Error> {
    let mut roots = roots.iter().copied();
    let mut pending = Vec::new();
    let mut seen = IdSet::default();
    while let Some(e) = pending.pop().or_else(|| roots.next()) {
        ctx.check()?;
        match ctx.view(e)? {
            NodeView::Symbol(_) => {
                if !finite_symbol(ctx, e)? {
                    return Ok(false);
                }
            }
            NodeView::Integer(_) | NodeView::Rational(_) => {}
            _ if !seen.insert(e) => {}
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
    Ok(true)
}

/// Handle interning shared by the Lean and exact-checker tree adapters.
/// IDs are local to a single translation, not hashes of expression content.
#[derive(Default)]
pub(crate) struct AtomTable {
    ids: IdMap<Expr, usize>,
    handles: Vec<Expr>,
}

impl AtomTable {
    pub(crate) fn len(&self) -> usize {
        self.handles.len()
    }
    pub(crate) fn intern(&mut self, e: Expr) -> usize {
        *self.ids.entry(e).or_insert_with(|| {
            let id = self.handles.len();
            self.handles.push(e);
            id
        })
    }

    pub(crate) fn handle(&self, id: usize) -> Expr {
        self.handles[id]
    }
}

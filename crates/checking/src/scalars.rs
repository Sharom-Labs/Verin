//! The finite scalar interpretation shared by the algebraic checker and
//! the Lean adapter. A domain that merely contains finite numbers (such
//! as ExtendedReals) is not evidence that every member is finite.

use verin_kernel::{
    BuiltinFunction, Ctx, Error, Expr, FactBits, IdMap, IdSet, NodeView, StandardDomain,
};

pub(crate) fn finite_symbol(ctx: &Ctx<'_>, symbol: Expr) -> Result<bool, Error> {
    let facts = ctx.stored_facts(symbol)?;
    Ok(facts.domain.standard.contains(StandardDomain::COMPLEXES)
        && facts.domain.shape.is_none()
        && facts.bits.contains(FactBits::SCALAR))
}

/// Whether the parts that sums, products, and powers of `roots` combine can
/// stand for commuting finite numbers. An infinity (`∞ - ∞` has no value), a
/// value known only as a member of an extended set, a matrix, a vector, and
/// an operator cannot: `(x + 1)·∞` is not `x·∞ + ∞`, nor `A·B` `B·A`.
/// Arguments of other functions are not entered: `∞` may bound an integral.
fn finite_operands(ctx: &Ctx<'_>, roots: &[Expr]) -> Result<bool, Error> {
    let mut pending = roots.to_vec();
    let mut seen = IdSet::default();
    while let Some(e) = pending.pop() {
        ctx.check()?;
        match ctx.view(e)? {
            NodeView::Integer(_) | NodeView::Rational(_) | NodeView::Symbol(_) => {}
            NodeView::Function(_) | NodeView::Lambda { .. } | NodeView::Operator { .. } => {
                return Ok(false);
            }
            _ if !seen.insert(e) => {}
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Add.id()
                || function == BuiltinFunction::Multiply.id()
                || function == BuiltinFunction::Power.id() =>
            {
                pending.extend_from_slice(arguments);
            }
            NodeView::Guarded { value, .. } => pending.push(value),
            NodeView::Call { .. } | NodeView::Apply { .. } => {
                let domain = &ctx.stored_facts(e)?.domain;
                let extended = StandardDomain::EXTENDED_REALS | StandardDomain::EXTENDED_COMPLEXES;
                if domain.shape.is_some()
                    || domain.standard.contains(extended)
                        && !domain.standard.contains(StandardDomain::FINITE)
                {
                    return Ok(false);
                }
            }
            _ => {}
        }
    }
    Ok(true)
}

/// Whether `roots` can be read as commutative algebra over ℂ: every symbol
/// is a finite scalar, and so is every part they combine, as far as known.
pub(crate) fn finite_symbols(ctx: &Ctx<'_>, roots: &[Expr]) -> Result<bool, Error> {
    if !finite_operands(ctx, roots)? {
        return Ok(false);
    }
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

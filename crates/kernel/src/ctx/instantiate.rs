//! Putting values in for the parameters of a lambda. Every application goes
//! through here, so that a value keeps its meaning wherever it lands:
//!
//! - under a nested lambda its free slots are lifted past that lambda's own;
//! - under a quantifier that binds a symbol the value mentions, the
//!   application is refused, as substitution does.

use crate::ctx::binders::bound_symbols;
use crate::handles::Handles;
use crate::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, IdMap, IdSet, NodeView};

/// An untyped lambda can apply itself forever. Bound the applications one
/// application may set off inside another, whatever the time limit.
const MAX_NESTED_CALLS: u32 = 64;

/// Nodes visited before results are remembered. A small body is done sooner
/// and allocates no table; a large shared one stays linear.
const UNREMEMBERED: u32 = 64;

impl Ctx<'_> {
    /// `body`, the body of a lambda with one parameter per value, with the
    /// values put in and rebuilt through construction.
    #[doc(hidden)]
    pub fn instantiate_body(&self, body: Expr, values: &[Expr]) -> Result<Expr, Error> {
        self.instantiate_nested(body, values, 0)
    }

    pub(super) fn instantiate_nested(
        &self,
        body: Expr,
        values: &[Expr],
        calls: u32,
    ) -> Result<Expr, Error> {
        if calls >= MAX_NESTED_CALLS {
            return Err(invalid("too many nested lexical calls"));
        }
        Instantiation {
            ctx: self,
            values,
            lift: 0,
            calls: calls + 1,
            free: Vec::new(),
            memo: None,
            visited: 0,
        }
        .walk(body, 0)
    }

    /// `e` as it reads `depth` slots further in: its own free slots move
    /// past the slots bound in between.
    #[doc(hidden)]
    pub fn lift_slots(&self, e: Expr, depth: u32) -> Result<Expr, Error> {
        if depth == 0 {
            return Ok(e);
        }
        Instantiation {
            ctx: self,
            values: &[],
            lift: depth,
            calls: 0,
            free: Vec::new(),
            memo: None,
            visited: 0,
        }
        .walk(e, 0)
    }
}

struct Instantiation<'a, 'c, 'w> {
    ctx: &'c Ctx<'w>,
    values: &'a [Expr],
    /// Added to the free slots that are not parameters.
    lift: u32,
    calls: u32,
    /// The free symbols of each value, once a quantifier has been met.
    free: Vec<IdSet<Expr>>,
    memo: Option<IdMap<(Expr, u32), Expr>>,
    visited: u32,
}

impl Instantiation<'_, '_, '_> {
    /// `depth` counts the slots bound between the body and `e`.
    fn walk(&mut self, e: Expr, depth: u32) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let view = ctx.view(e)?;
        match view {
            NodeView::Integer(_)
            | NodeView::Rational(_)
            | NodeView::Symbol(_)
            | NodeView::Function(_) => return Ok(e),
            NodeView::Slot(slot) if slot < depth => return Ok(e),
            NodeView::Slot(slot) if depth == 0 => return self.slot(slot, 0),
            _ => {}
        }
        if let Some(memo) = &self.memo
            && let Some(&done) = memo.get(&(e, depth))
        {
            return Ok(done);
        }
        self.visited = self.visited.wrapping_add(1);
        if self.visited.is_multiple_of(256) {
            ctx.check()?;
        }
        // A value lifted once is reused at every place of the same depth.
        if self.memo.is_none()
            && (self.visited >= UNREMEMBERED || matches!(view, NodeView::Slot(_)))
        {
            self.memo = Some(IdMap::default());
        }
        let result = match view {
            NodeView::Slot(slot) => self.slot(slot, depth)?,
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Piecewise.id() => {
                ctx.rebuild_piecewise(e, arguments, |item, direct| {
                    if direct {
                        Ok(None)
                    } else {
                        self.walk(item, depth).map(Some)
                    }
                })?
            }
            NodeView::Call {
                function,
                arguments,
            } => {
                if let Some((body, bound)) = bound_symbols(function, arguments) {
                    self.refuse_capture(body, bound, depth)?;
                }
                match self.all(arguments, depth)? {
                    Some(new) => ctx.construct(function, new.as_slice())?,
                    None => e,
                }
            }
            NodeView::Apply { head, arguments } => {
                let new_head = self.walk(head, depth)?;
                match self.all(arguments, depth)? {
                    None if new_head == head => e,
                    None => ctx.apply_nested(new_head, arguments, self.calls)?,
                    Some(new) => ctx.apply_nested(new_head, new.as_slice(), self.calls)?,
                }
            }
            NodeView::Guarded { value, conditions } => {
                let new_value = self.walk(value, depth)?;
                match self.all(conditions, depth)? {
                    None if new_value == value => e,
                    None => ctx.guarded(new_value, conditions)?,
                    Some(new) => ctx.guarded(new_value, new.as_slice())?,
                }
            }
            NodeView::Lambda { arity, body } => {
                let inner = depth
                    .checked_add(arity)
                    .ok_or_else(|| invalid("too many nested parameters"))?;
                let new = self.walk(body, inner)?;
                if new == body {
                    e
                } else {
                    ctx.lambda(arity, new)?
                }
            }
            // An operator is its formula; a formula that depended on a
            // parameter is another operator, without the name.
            NodeView::Operator { formula, .. } => {
                let new = self.walk(formula, depth)?;
                if new == formula {
                    e
                } else {
                    ctx.restore_operator(None, ctx.force_tree(new)?)?
                }
            }
            // Stay lazy unless the computation itself depends on a slot.
            NodeView::Pending(_) if ctx.has_free_slot(e, depth, &|_| true)? => {
                self.walk(ctx.force(e)?, depth)?
            }
            _ => e,
        };
        if let Some(memo) = &mut self.memo {
            memo.insert((e, depth), result);
        }
        Ok(result)
    }

    /// What stands for a slot that is free `depth` slots inside the body.
    fn slot(&self, slot: u32, depth: u32) -> Result<Expr, Error> {
        if let Some(&value) = self.values.get((slot - depth) as usize) {
            return self.ctx.lift_slots(value, depth);
        }
        (slot - self.values.len() as u32)
            .checked_add(self.lift)
            .ok_or_else(|| invalid("too many nested parameters"))
            .and_then(|slot| self.ctx.slot(slot))
    }

    /// The parts rebuilt, or `None` when none changed.
    fn all(&mut self, parts: &[Expr], depth: u32) -> Result<Option<Handles>, Error> {
        for (index, &part) in parts.iter().enumerate() {
            let new = self.walk(part, depth)?;
            if new != part {
                let mut rebuilt = Handles::with_capacity(parts.len());
                rebuilt.extend_from_slice(&parts[..index]);
                rebuilt.push(new);
                for &rest in &parts[index + 1..] {
                    rebuilt.push(self.walk(rest, depth)?);
                }
                return Ok(Some(rebuilt));
            }
        }
        Ok(None)
    }

    /// Raises if a value that mentions one of the `bound` symbols would be
    /// put in the body they are bound in.
    fn refuse_capture(&mut self, body: Expr, bound: &[Expr], depth: u32) -> Result<(), Error> {
        if self.free.is_empty() {
            for &value in self.values {
                let mut free = IdSet::default();
                self.ctx.collect_free_symbols(value, &mut free)?;
                self.free.push(free);
            }
        }
        let captured = |slot: u32| {
            self.free
                .get(slot as usize)
                .is_some_and(|free| bound.iter().any(|symbol| free.contains(symbol)))
        };
        if (0..self.free.len() as u32).any(captured)
            && self.ctx.has_free_slot(body, depth, &captured)?
        {
            return Err(invalid(
                "an argument mentions a symbol that for_all or exists binds where it would be put; rename the bound symbol first",
            ));
        }
        Ok(())
    }
}

fn invalid(message: &str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "arguments".into(),
        },
        message,
    )
}

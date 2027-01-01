//! Putting values in for the parameters of a lambda. Every application goes
//! through here, so that a value keeps its meaning wherever it lands:
//!
//! - under a nested lambda its free slots are lifted past that lambda's own;
//! - under a call that binds a symbol the value mentions (`for_all`,
//!   `limit`), the application is refused, as substitution does.

use crate::ctx::binders::SymbolScope;
use crate::handles::Handles;
use crate::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, FunctionId, IdMap, IdSet, NodeView};

/// An untyped lambda can apply itself forever, so what applications set off
/// inside one another is bounded, by how deep it nests: one level for each
/// expression entered on the way, and two for each application.
///
/// Reserve separately for an outer walk, the dynamically nested chain
/// and its final body. Each has the same budget in all native builds.
const MAX_LEVELS: u32 = crate::MAX_EXPRESSION_DEPTH as u32;

/// Nodes visited before results are remembered. A small body is done sooner
/// and allocates no table; a large shared one stays linear.
pub(super) const UNREMEMBERED: u32 = 64;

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
        outer: u32,
    ) -> Result<Expr, Error> {
        if outer > MAX_LEVELS {
            return Err(too_deep());
        }
        Instantiation {
            ctx: self,
            values,
            lift: 0,
            outermost: outer == 0,
            level: outer + 2,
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
            outermost: true,
            level: 0,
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
    /// Not set off by another application: however deep its body is, only
    /// what is applied inside it counts.
    outermost: bool,
    /// How deep the walk is, with the applications around this one.
    level: u32,
    /// The free symbols of each value, once a call that binds some is met.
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
        if let Some(done) = self.remembered(e, view, depth)? {
            return Ok(done);
        }
        self.level += 1;
        let result = self.rebuild(e, view, depth)?;
        self.level -= 1;
        self.remember(e, depth, result);
        Ok(result)
    }

    /// The result for a part met before. Notices a time limit or an
    /// interruption.
    #[inline(never)]
    fn remembered(
        &mut self,
        e: Expr,
        view: NodeView<'_>,
        depth: u32,
    ) -> Result<Option<Expr>, Error> {
        if let Some(memo) = &self.memo
            && let Some(&done) = memo.get(&(e, depth))
        {
            return Ok(Some(done));
        }
        self.visited = self.visited.wrapping_add(1);
        if self.visited.is_multiple_of(256) {
            self.ctx.check()?;
        }
        // A value lifted once is reused at every place of the same depth.
        if self.memo.is_none()
            && (self.visited >= UNREMEMBERED || matches!(view, NodeView::Slot(_)))
        {
            self.memo = Some(IdMap::default());
        }
        Ok(None)
    }

    #[inline(never)]
    fn remember(&mut self, e: Expr, depth: u32, result: Expr) {
        if let Some(memo) = &mut self.memo {
            memo.insert((e, depth), result);
        }
    }

    /// Each kind of node has its own function: the walk is as deep as the
    /// expression, and no level should pay for the variables of the others.
    fn rebuild(&mut self, e: Expr, view: NodeView<'_>, depth: u32) -> Result<Expr, Error> {
        match view {
            NodeView::Slot(slot) => self.slot(slot, depth),
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Piecewise.id() => self.piecewise(e, arguments, depth),
            NodeView::Call {
                function,
                arguments,
            } => self.call(e, function, arguments, depth),
            NodeView::Apply { head, arguments } => self.application(e, head, arguments, depth),
            NodeView::Guarded { value, conditions } => self.guarded(e, value, conditions, depth),
            NodeView::Lambda { arity, body } => self.lambda(e, arity, body, depth),
            NodeView::Operator { formula, .. } => self.operator(e, formula, depth),
            NodeView::Pending(_) => self.pending(e, depth),
            _ => Ok(e),
        }
    }

    #[inline(never)]
    fn piecewise(&mut self, e: Expr, arguments: &[Expr], depth: u32) -> Result<Expr, Error> {
        self.ctx.rebuild_piecewise(e, arguments, |item, direct| {
            if direct {
                Ok(None)
            } else {
                self.walk(item, depth).map(Some)
            }
        })
    }

    #[inline(never)]
    fn call(
        &mut self,
        e: Expr,
        function: FunctionId,
        arguments: &[Expr],
        depth: u32,
    ) -> Result<Expr, Error> {
        if !self.values.is_empty()
            && let Some(scope) = self.ctx.symbol_scope(function, arguments)?
        {
            self.enter_scope(function, scope, arguments, depth)?;
        }
        let mut new = Handles::with_capacity(0);
        if self.all(arguments, depth, &mut new)? {
            self.ctx.construct(function, new.as_slice())
        } else {
            Ok(e)
        }
    }

    #[inline(never)]
    fn application(
        &mut self,
        e: Expr,
        head: Expr,
        arguments: &[Expr],
        depth: u32,
    ) -> Result<Expr, Error> {
        let new_head = self.walk(head, depth)?;
        let mut new = Handles::with_capacity(0);
        let changed = self.all(arguments, depth, &mut new)?;
        if !changed && new_head == head {
            return Ok(e);
        }
        let new = if changed { new.as_slice() } else { arguments };
        // Re-entering this exact application with the same arguments
        // cannot make progress. Stop before allocating a chain of frames.
        if !self.outermost
            && depth == 0
            && new == self.values
            && let NodeView::Lambda { body, .. } = self.ctx.view(new_head)?
            && body == e
        {
            return Err(too_deep());
        }
        let outer = if self.outermost { 1 } else { self.level };
        self.ctx.apply_nested(new_head, new, outer)
    }

    #[inline(never)]
    fn guarded(
        &mut self,
        e: Expr,
        value: Expr,
        conditions: &[Expr],
        depth: u32,
    ) -> Result<Expr, Error> {
        let new_value = self.walk(value, depth)?;
        let mut new = Handles::with_capacity(0);
        if self.all(conditions, depth, &mut new)? {
            self.ctx.guarded(new_value, new.as_slice())
        } else if new_value == value {
            Ok(e)
        } else {
            self.ctx.guarded(new_value, conditions)
        }
    }

    #[inline(never)]
    fn lambda(&mut self, e: Expr, arity: u32, body: Expr, depth: u32) -> Result<Expr, Error> {
        let inner = depth
            .checked_add(arity)
            .ok_or_else(|| invalid("too many nested parameters"))?;
        let new = self.walk(body, inner)?;
        if new == body {
            Ok(e)
        } else {
            self.ctx.lambda(arity, new)
        }
    }

    /// An operator is its formula; a formula that depended on a parameter
    /// is another operator, without the name.
    #[inline(never)]
    fn operator(&mut self, e: Expr, formula: Expr, depth: u32) -> Result<Expr, Error> {
        let new = self.walk(formula, depth)?;
        if new == formula {
            Ok(e)
        } else {
            let new = self.ctx.force_tree(new)?;
            self.ctx.restore_operator(None, new)
        }
    }

    /// Stays lazy unless the computation itself depends on a slot.
    #[inline(never)]
    fn pending(&mut self, e: Expr, depth: u32) -> Result<Expr, Error> {
        if self.ctx.has_free_slot(e, depth, &|_| true)? {
            self.walk(self.ctx.force(e)?, depth)
        } else {
            Ok(e)
        }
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

    /// Whether any part changed; then `new` holds all of them, rebuilt.
    #[inline(never)]
    fn all(&mut self, parts: &[Expr], depth: u32, new: &mut Handles) -> Result<bool, Error> {
        let mut changed = false;
        for (index, &part) in parts.iter().enumerate() {
            let e = self.walk(part, depth)?;
            if !changed && e != part {
                changed = true;
                new.reserve(parts.len());
                new.extend_from_slice(&parts[..index]);
            }
            if changed {
                new.push(e);
            }
        }
        Ok(changed)
    }

    /// Checks that the values may go where a call of `function` binds
    /// symbols: none mentions a symbol bound there, and where a parameter
    /// stands for the bound symbol itself, its value is one that nothing
    /// else there means.
    #[inline(never)]
    fn enter_scope(
        &mut self,
        function: FunctionId,
        scope: SymbolScope<'_>,
        arguments: &[Expr],
        depth: u32,
    ) -> Result<(), Error> {
        let ctx = self.ctx;
        for &entry in scope.bound() {
            let (own, new) = match ctx.view(entry)? {
                NodeView::Symbol(_) => (None, entry),
                NodeView::Slot(slot) if slot >= depth => {
                    (Some(slot - depth), self.slot(slot, depth)?)
                }
                _ => continue,
            };
            let clash = match ctx.view(new)? {
                NodeView::Symbol(_) => self.symbol_clash(scope, arguments, depth, own, new)?,
                NodeView::Slot(slot) => {
                    self.slot_clash(scope, arguments, depth, own, slot - depth)?
                }
                _ => {
                    return Err(invalid(&format!(
                        "{} is taken in its variable, so only a symbol can be put in for the variable, not a value",
                        self.name(function),
                    )));
                }
            };
            if clash {
                return Err(invalid(&format!(
                    "an argument mentions a symbol that {} binds where it would be put; rename the bound symbol first",
                    self.name(function),
                )));
            }
        }
        Ok(())
    }

    fn name(&self, function: FunctionId) -> &str {
        let descriptor = self.ctx.registry().function_descriptor(function);
        descriptor.map_or("a call", |descriptor| &descriptor.name)
    }

    /// Whether another part than `own` would mean `symbol` in the scope
    /// that binds it.
    fn symbol_clash(
        &mut self,
        scope: SymbolScope<'_>,
        arguments: &[Expr],
        depth: u32,
        own: Option<u32>,
        symbol: Expr,
    ) -> Result<bool, Error> {
        if own.is_some() {
            for part in scope.inside(arguments) {
                if self.ctx.has_free_symbol(part, symbol)? {
                    return Ok(true);
                }
            }
        }
        if self.free.is_empty() {
            for &value in self.values {
                let mut free = IdSet::default();
                self.ctx.collect_free_symbols(value, &mut free)?;
                self.free.push(free);
            }
        }
        let captured = |slot: u32| {
            Some(slot) != own
                && self
                    .free
                    .get(slot as usize)
                    .is_some_and(|free| free.contains(&symbol))
        };
        if !(0..self.free.len() as u32).any(captured) {
            return Ok(false);
        }
        self.any_inside(scope, arguments, depth, &captured)
    }

    /// The same for a slot that becomes slot `new` outside the body.
    fn slot_clash(
        &self,
        scope: SymbolScope<'_>,
        arguments: &[Expr],
        depth: u32,
        own: Option<u32>,
        new: u32,
    ) -> Result<bool, Error> {
        let mut mentions = Vec::with_capacity(self.values.len());
        for &value in self.values {
            mentions.push(self.ctx.has_free_slot(value, 0, &|slot| slot == new)?);
        }
        self.any_inside(scope, arguments, depth, &|slot| {
            Some(slot) != own
                && match mentions.get(slot as usize) {
                    Some(&mentions) => mentions,
                    None => slot - mentions.len() as u32 + self.lift == new,
                }
        })
    }

    fn any_inside(
        &self,
        scope: SymbolScope<'_>,
        arguments: &[Expr],
        depth: u32,
        wanted: &dyn Fn(u32) -> bool,
    ) -> Result<bool, Error> {
        for part in scope.inside(arguments) {
            if self.ctx.has_free_slot(part, depth, wanted)? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

#[cold]
fn too_deep() -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "function".into(),
        },
        format!(
            "this application sets off others more than {MAX_LEVELS} levels deep inside it, so it was stopped; it may never end, as (f ↦ f(f))(f ↦ f(f)) does not"
        ),
    )
}

#[cold]
fn invalid(message: &str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "arguments".into(),
        },
        message,
    )
}

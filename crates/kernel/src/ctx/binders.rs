//! Which symbols and lexical slots an expression depends on, seen through
//! its binders: a lambda binds slots; `for_all`, `limit`, and the other
//! functions registered with a [`SymbolBinding`] bind symbols.

use super::instantiate::UNREMEMBERED;
use crate::{BuiltinFunction, Ctx, Error, Expr, FunctionId, IdSet, NodeView, SymbolBinding, Value};

/// The registered name of the call that keeps the names a binder was
/// written with, `binder_names(value, names...)`. They are for display: the
/// value does not depend on them.
#[doc(hidden)]
pub const BINDER_NAMES: &str = "binder_names";

/// Where an argument of a call that binds symbols stands.
#[doc(hidden)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArgumentScope {
    /// It names bound symbols.
    Names,
    /// The symbols are bound in it.
    Inside,
    /// It means the same as outside the call, such as the point of a limit.
    Outside,
}

/// The symbols a call binds, and where.
#[doc(hidden)]
#[derive(Clone, Copy, Debug)]
pub struct SymbolScope<'a> {
    binding: SymbolBinding,
    arguments: usize,
    bound: &'a [Expr],
}

impl<'a> SymbolScope<'a> {
    /// What stands in the place of the bound symbols. An entry that is not
    /// a symbol, such as `f(t)` among the unknowns of `solve`, binds
    /// nothing and is an ordinary part.
    #[inline]
    pub fn bound(&self) -> &'a [Expr] {
        self.bound
    }

    /// Whether the value of the call depends on the bound symbol, as an
    /// antiderivative in `x` is a function of `x`.
    #[inline]
    pub fn depends_on_bound(&self) -> bool {
        self.binding == SymbolBinding::Antiderivative
    }

    #[inline]
    pub fn argument(&self, index: usize) -> ArgumentScope {
        let named = match self.binding {
            SymbolBinding::BeforeBody => index + 1 < self.arguments,
            SymbolBinding::AfterElement => (1..=self.bound.len()).contains(&index),
            _ => index == 1,
        };
        if named {
            ArgumentScope::Names
        } else if index > 1 && matches!(self.binding, SymbolBinding::Second { .. }) {
            ArgumentScope::Outside
        } else {
            ArgumentScope::Inside
        }
    }

    /// The arguments the symbols are bound in, of the call this scope was
    /// read from.
    pub fn inside<'b>(
        &self,
        arguments: &'b [Expr],
    ) -> impl Iterator<Item = Expr> + use<'b, '_, 'a> {
        arguments
            .iter()
            .enumerate()
            .filter(|&(index, _)| self.argument(index) == ArgumentScope::Inside)
            .map(|(_, &argument)| argument)
    }
}

/// What a walk over the free occurrences of symbols goes through next.
struct Occurrences {
    seen: IdSet<Expr>,
    stack: Vec<Expr>,
    names_head: Option<FunctionId>,
}

impl<'w> Ctx<'w> {
    /// The value and display-only names of an outer binder annotation.
    #[doc(hidden)]
    pub fn binder_names(&self, e: Expr) -> Result<Option<(Expr, &'w [Expr])>, Error> {
        self.workspace.binder_names(e)
    }

    /// How the calls of `function` bind symbols, if they do.
    #[doc(hidden)]
    #[inline]
    pub fn symbol_binding(&self, function: FunctionId) -> Option<SymbolBinding> {
        if function == BuiltinFunction::ForAll.id() || function == BuiltinFunction::Exists.id() {
            return Some(SymbolBinding::BeforeBody);
        }
        let descriptor = self.registry().function_descriptor(function)?;
        descriptor.properties.binds_symbols
    }

    /// The symbols a call of `function` with these arguments binds.
    #[doc(hidden)]
    #[inline]
    pub fn symbol_scope<'a>(
        &self,
        function: FunctionId,
        arguments: &'a [Expr],
    ) -> Result<Option<SymbolScope<'a>>, Error>
    where
        'w: 'a,
    {
        let Some(binding) = self.symbol_binding(function) else {
            return Ok(None);
        };
        let bound = match (binding, arguments) {
            (SymbolBinding::BeforeBody, [bound @ .., _]) => bound,
            (SymbolBinding::AfterElement, [_, bound @ .., last]) => {
                if matches!(self.view(*last)?, NodeView::Symbol(_)) {
                    &arguments[1..]
                } else {
                    bound
                }
            }
            (SymbolBinding::Second { fewest, most }, [_, variable, ..])
                if (fewest.into()..=most.into()).contains(&arguments.len()) =>
            {
                std::slice::from_ref(variable)
            }
            (SymbolBinding::Antiderivative, [_, variable]) => std::slice::from_ref(variable),
            (SymbolBinding::SecondTuple, [_, unknowns, ..]) => match self.view(*unknowns)? {
                NodeView::Call {
                    function,
                    arguments,
                } if function == BuiltinFunction::Tuple.id() => arguments,
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        Ok(Some(SymbolScope {
            binding,
            arguments: arguments.len(),
            bound,
        }))
    }

    /// Adds the symbols occurring free in `root` to `found`: every symbol
    /// reachable from it except those a call binds in its arguments.
    /// Pending values are forced. Each distinct node is visited once, and
    /// once more for every distinct symbol that is bound somewhere in
    /// `root` and also met.
    #[doc(hidden)]
    pub fn collect_free_symbols(&self, root: Expr, found: &mut IdSet<Expr>) -> Result<(), Error> {
        let mut added = IdSet::default();
        let mut bound = IdSet::default();
        let mut walk = self.occurrences(root);
        while let Some(e) = walk.stack.pop() {
            if let NodeView::Symbol(_) = self.view(e)? {
                if found.insert(e) {
                    added.insert(e);
                }
            } else {
                self.enter(e, None, &mut walk, &mut bound)?;
            }
        }
        for symbol in bound {
            if added.contains(&symbol) && !self.has_free_symbol(root, symbol)? {
                found.remove(&symbol);
            }
        }
        Ok(())
    }

    /// Whether `symbol` occurs free in `root`. Each distinct node is
    /// visited at most once.
    #[doc(hidden)]
    pub fn has_free_symbol(&self, root: Expr, symbol: Expr) -> Result<bool, Error> {
        let mut walk = self.occurrences(root);
        while let Some(e) = walk.stack.pop() {
            if e == symbol {
                return Ok(true);
            }
            self.enter(e, Some(symbol), &mut walk, &mut IdSet::default())?;
        }
        Ok(false)
    }

    fn occurrences(&self, root: Expr) -> Occurrences {
        Occurrences {
            seen: IdSet::default(),
            stack: vec![root],
            names_head: self.registry().function(BINDER_NAMES),
        }
    }

    /// Queues the parts of `e`, unless it was entered before. Arguments in
    /// which `hidden` is bound are left out. Symbols a call binds are not
    /// occurrences; they go to `bound`.
    fn enter(
        &self,
        e: Expr,
        hidden: Option<Expr>,
        walk: &mut Occurrences,
        bound: &mut IdSet<Expr>,
    ) -> Result<(), Error> {
        if !walk.seen.insert(e) {
            return Ok(());
        }
        if walk.seen.len().is_multiple_of(1024) {
            self.check()?;
        }
        match self.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } => {
                if let Some(scope) = self.symbol_scope(function, arguments)? {
                    for &entry in scope.bound() {
                        if !matches!(self.view(entry)?, NodeView::Symbol(_)) {
                            walk.stack.push(entry);
                            continue;
                        }
                        bound.insert(entry);
                        if scope.depends_on_bound() {
                            walk.stack.push(entry);
                        }
                    }
                    let hides = hidden.is_some_and(|symbol| scope.bound().contains(&symbol));
                    for (index, &argument) in arguments.iter().enumerate() {
                        match scope.argument(index) {
                            ArgumentScope::Outside => walk.stack.push(argument),
                            ArgumentScope::Inside if !hides => walk.stack.push(argument),
                            _ => {}
                        }
                    }
                } else if walk.names_head == Some(function) {
                    walk.stack.extend(arguments.first());
                } else {
                    walk.stack.extend_from_slice(arguments);
                }
            }
            NodeView::Apply { head, arguments } => {
                walk.stack.push(head);
                walk.stack.extend_from_slice(arguments);
            }
            NodeView::Guarded { value, conditions } => {
                walk.stack.push(value);
                walk.stack.extend_from_slice(conditions);
            }
            NodeView::Lambda { body, .. } | NodeView::Operator { formula: body, .. } => {
                walk.stack.push(body);
            }
            NodeView::Pending(_) => walk.stack.push(self.force(e)?),
            NodeView::Integer(_)
            | NodeView::Rational(_)
            | NodeView::Symbol(_)
            | NodeView::Function(_)
            | NodeView::Slot(_) => {}
        }
        Ok(())
    }

    /// Whether `root`, read inside `depth` enclosing slots, has a slot free
    /// there whose number `wanted` accepts. A pending value counts by the
    /// arguments it was made from and is not forced.
    pub(super) fn has_free_slot(
        &self,
        root: Expr,
        depth: u32,
        wanted: &dyn Fn(u32) -> bool,
    ) -> Result<bool, Error> {
        fn expressions(value: &Value, depth: u32, stack: &mut Vec<(Expr, u32)>) {
            match value {
                Value::Expr(e) => stack.push((*e, depth)),
                Value::List(items) => {
                    for item in items {
                        expressions(item, depth, stack);
                    }
                }
                _ => {}
            }
        }
        let mut seen = IdSet::default();
        let mut visited = 0u32;
        let mut stack = Vec::with_capacity(16);
        stack.push((root, depth));
        while let Some((e, depth)) = stack.pop() {
            let inner = match self.view(e)? {
                NodeView::Slot(slot) => {
                    if slot.checked_sub(depth).is_some_and(wanted) {
                        return Ok(true);
                    }
                    continue;
                }
                NodeView::Integer(_)
                | NodeView::Rational(_)
                | NodeView::Symbol(_)
                | NodeView::Function(_) => continue,
                view => view,
            };
            visited = visited.wrapping_add(1);
            if visited.is_multiple_of(1024) {
                self.check()?;
            }
            // A small expression is done sooner than a table of its parts.
            if visited > UNREMEMBERED && !seen.insert((e, depth)) {
                continue;
            }
            match inner {
                NodeView::Lambda { arity, body } => stack.push((body, depth.saturating_add(arity))),
                NodeView::Operator { formula, .. } => stack.push((formula, depth)),
                NodeView::Pending(id) => {
                    if let Some(entry) = self.store().pending(id) {
                        for argument in &entry.spec.arguments {
                            expressions(argument, depth, &mut stack);
                        }
                    }
                }
                NodeView::Call { arguments, .. } => {
                    stack.extend(arguments.iter().map(|&a| (a, depth)));
                }
                NodeView::Apply { head, arguments } => {
                    stack.push((head, depth));
                    stack.extend(arguments.iter().map(|&a| (a, depth)));
                }
                NodeView::Guarded { value, conditions } => {
                    stack.push((value, depth));
                    stack.extend(conditions.iter().map(|&a| (a, depth)));
                }
                _ => {}
            }
        }
        Ok(false)
    }
}

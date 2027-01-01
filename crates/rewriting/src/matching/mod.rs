//! The matcher: syntactic matching with backtracking, then commutative and
//! associative-commutative matching (see [`commutative`]).
//!
//! Matching is written in continuation style: matching a pattern against a
//! subject calls `next` once for every way it matches, with the bindings in
//! place, until `next` returns `true` (accepted). Bindings are undone on
//! the way back, so the caller sees every match in a fixed order that
//! depends only on the pattern and the subject's canonical structure, never
//! on creation order or threads. Every few thousand steps the matcher calls
//! `ctx.check()`, so long searches can be cancelled.

mod commutative;
mod ordered;
pub(crate) mod pattern;

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView};

pub(crate) use pattern::{CallKind, Pattern, Variable};

/// What runs after a successful (partial) match. Returns `true` to accept.
pub(crate) type Next<'n, 'c, 'w> = dyn FnMut(&mut Matcher<'c, 'w>) -> Result<bool, Error> + 'n;

/// Steps between cancellation checks.
const CHECK_INTERVAL: u32 = 4096;

pub(crate) struct Matcher<'c, 'w> {
    pub(crate) ctx: &'c Ctx<'w>,
    variables: &'c [Variable],
    bindings: Vec<Option<Expr>>,
    work: u32,
}

impl<'c, 'w> Matcher<'c, 'w> {
    pub(crate) fn new(ctx: &'c Ctx<'w>, variables: &'c [Variable]) -> Self {
        Matcher {
            ctx,
            variables,
            bindings: vec![None; variables.len()],
            work: 0,
        }
    }

    /// The current bindings, by placeholder number.
    pub(crate) fn bindings(&self) -> &[Option<Expr>] {
        &self.bindings
    }

    fn tick(&mut self) -> Result<(), Error> {
        self.work += 1;
        if self.work >= CHECK_INTERVAL {
            self.work = 0;
            self.ctx.check()?;
        }
        Ok(())
    }

    /// Calls `next` for every way `p` matches `s`.
    pub(crate) fn match_one(
        &mut self,
        p: &Pattern,
        s: Expr,
        next: &mut Next<'_, 'c, 'w>,
    ) -> Result<bool, Error> {
        self.tick()?;
        match p {
            Pattern::Literal(e) => {
                if *e == s {
                    next(self)
                } else {
                    Ok(false)
                }
            }
            Pattern::Variable(index) => self.bind(*index, s, next),
            Pattern::Call {
                function,
                arguments,
                kind: kind @ (CallKind::Commutative | CallKind::AssociativeCommutative),
            } => self.commutative(
                p,
                *function,
                *kind == CallKind::AssociativeCommutative,
                arguments,
                s,
                next,
            ),
            _ => self.ordered(p, s, next),
        }
    }

    fn sequence_minimum(&self, p: &Pattern) -> Option<u8> {
        match p {
            Pattern::Variable(index) => self.variables[*index as usize].minimum,
            _ => None,
        }
    }

    /// Binds placeholder `index` to `value` (or checks an existing binding)
    /// if `value` satisfies its constraints, then calls `next`.
    pub(crate) fn bind(
        &mut self,
        index: u32,
        value: Expr,
        next: &mut Next<'_, 'c, 'w>,
    ) -> Result<bool, Error> {
        let slot = index as usize;
        if let Some(bound) = self.bindings[slot] {
            return if bound == value {
                next(self)
            } else {
                Ok(false)
            };
        }
        if !self.admits(index, value)? {
            return Ok(false);
        }
        self.bindings[slot] = Some(value);
        let accepted = next(self);
        self.bindings[slot] = None;
        accepted
    }

    /// Binds placeholder `index` to its default, which needs no proof: the
    /// rule's author chose it.
    pub(crate) fn bind_default(
        &mut self,
        index: u32,
        next: &mut Next<'_, 'c, 'w>,
    ) -> Result<bool, Error> {
        let slot = index as usize;
        let Some(default) = self.variables[slot].default else {
            return Ok(false);
        };
        if let Some(bound) = self.bindings[slot] {
            return if bound == default {
                next(self)
            } else {
                Ok(false)
            };
        }
        self.bindings[slot] = Some(default);
        let accepted = next(self);
        self.bindings[slot] = None;
        accepted
    }

    fn admits(&self, index: u32, value: Expr) -> Result<bool, Error> {
        let variable = &self.variables[index as usize];
        match variable.restrict {
            Some(pattern::Restriction::Matrix) => {
                if !self
                    .ctx
                    .facts(value)?
                    .domain
                    .shape
                    .as_ref()
                    .is_some_and(|shape| shape.0.len() == 2)
                {
                    return Ok(false);
                }
            }
            Some(pattern::Restriction::Head(head)) => match self.ctx.view(value)? {
                NodeView::Call { function, .. } if function == head => {}
                _ => return Ok(false),
            },
            None => {}
        }
        variable.domain.admits(self.ctx, value)
    }

    /// Whether `p` with the current bindings put in is `s`. Bindings that
    /// make it undefined (a default exponent −1 on 0) don't match.
    fn rebuilds(&self, p: &Pattern, s: Expr) -> Result<bool, Error> {
        match self.instantiate(p) {
            Ok(value) => Ok(value == s),
            Err(error) if matches!(error.kind, verin_kernel::ErrorKind::Undefined { .. }) => {
                Ok(false)
            }
            Err(error) => Err(error),
        }
    }

    /// `p` with the current bindings put in, built through construction.
    /// Every placeholder in `p` must be bound.
    pub(crate) fn instantiate(&self, p: &Pattern) -> Result<Expr, Error> {
        match p {
            Pattern::Literal(e) => Ok(*e),
            Pattern::Variable(index) => self.bindings[*index as usize].ok_or_else(|| {
                Error::new(
                    verin_kernel::ErrorKind::Internal,
                    "instantiating a pattern with an unbound placeholder",
                )
            }),
            Pattern::Call {
                function,
                arguments,
                ..
            } => {
                let mut values = Vec::with_capacity(arguments.len());
                for argument in arguments.iter() {
                    self.instantiate_argument(argument, &mut values)?;
                }
                self.ctx.construct(*function, &values)
            }
            Pattern::Apply { head, arguments } => {
                let head = self.instantiate(head)?;
                let mut values = Vec::with_capacity(arguments.len());
                for argument in arguments.iter() {
                    self.instantiate_argument(argument, &mut values)?;
                }
                self.ctx.apply(head, &values)
            }
        }
    }

    fn instantiate_argument(
        &self,
        argument: &Pattern,
        values: &mut Vec<Expr>,
    ) -> Result<(), Error> {
        let value = self.instantiate(argument)?;
        if self.sequence_minimum(argument).is_some()
            && let NodeView::Call {
                function,
                arguments,
            } = self.ctx.view(value)?
            && function == BuiltinFunction::Tuple.id()
        {
            values.extend_from_slice(arguments);
        } else {
            values.push(value);
        }
        Ok(())
    }
}

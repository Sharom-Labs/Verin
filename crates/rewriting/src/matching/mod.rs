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
                kind: CallKind::Ordered,
            } => {
                if let NodeView::Call {
                    function: g,
                    arguments: items,
                } = self.ctx.view(s)?
                    && g == *function
                    && items.len() == arguments.len()
                    && self.sequence(arguments, items, next)?
                {
                    return Ok(true);
                }
                self.collapse(p, arguments, s, next)
            }
            Pattern::Call {
                function,
                arguments,
                kind: CallKind::SequenceOrdered,
            } => {
                if let NodeView::Call {
                    function: subject_head,
                    arguments: items,
                } = self.ctx.view(s)?
                    && subject_head == *function
                {
                    self.sequence(arguments, items, next)
                } else {
                    Ok(false)
                }
            }
            Pattern::Call {
                function,
                arguments,
                kind: CallKind::AssociativeOrdered,
            } => {
                if let NodeView::Call {
                    function: head,
                    arguments: items,
                } = self.ctx.view(s)?
                    && head == *function
                    && self.associative_ordered(*function, arguments, items, &mut |m| {
                        if m.instantiate(p)? == s {
                            next(m)
                        } else {
                            Ok(false)
                        }
                    })?
                {
                    return Ok(true);
                }
                self.collapse(p, arguments, s, next)
            }
            Pattern::Call {
                function,
                arguments,
                kind,
            } => self.commutative(
                p,
                *function,
                *kind == CallKind::AssociativeCommutative,
                arguments,
                s,
                next,
            ),
            Pattern::Apply { head, arguments } => {
                let NodeView::Apply {
                    head: subject_head,
                    arguments: items,
                } = self.ctx.view(s)?
                else {
                    return Ok(false);
                };
                if items.len() != arguments.len()
                    && !arguments.iter().any(|p| self.sequence_minimum(p).is_some())
                {
                    return Ok(false);
                }
                self.match_one(head, subject_head, &mut |m| {
                    m.sequence(arguments, items, &mut *next)
                })
            }
        }
    }

    /// Matches patterns and subjects pairwise, left to right.
    fn sequence(
        &mut self,
        patterns: &[Pattern],
        subjects: &[Expr],
        next: &mut Next<'_, 'c, 'w>,
    ) -> Result<bool, Error> {
        let Some((p, rest)) = patterns.split_first() else {
            return if subjects.is_empty() {
                next(self)
            } else {
                Ok(false)
            };
        };
        if let Pattern::Variable(index) = p
            && let Some(minimum) = self.sequence_minimum(p)
        {
            let required = rest
                .iter()
                .map(|p| self.sequence_minimum(p).map_or(1, usize::from))
                .sum::<usize>();
            let Some(maximum) = subjects.len().checked_sub(required) else {
                return Ok(false);
            };
            let minimum = usize::from(minimum);
            for length in (if rest.is_empty() {
                minimum.max(maximum)
            } else {
                minimum
            })..=maximum
            {
                self.tick()?;
                let (run, tail) = subjects.split_at(length);
                let tuple = self.ctx.construct_builtin(BuiltinFunction::Tuple, run)?;
                if self.bind(*index, tuple, &mut |m| m.sequence(rest, tail, next))? {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        let Some((&s, subjects)) = subjects.split_first() else {
            return Ok(false);
        };
        self.match_one(p, s, &mut |m| m.sequence(rest, subjects, &mut *next))
    }

    fn sequence_minimum(&self, p: &Pattern) -> Option<u8> {
        match p {
            Pattern::Variable(index) => self.variables[*index as usize].minimum,
            _ => None,
        }
    }

    /// An ordered call whose arguments are all optional but one also
    /// matches a subject that is not such a call: the optional arguments
    /// take their defaults and the one left matches the whole subject
    /// (`x^n` with `n` defaulting to 1 matches `x`). Kept only when the
    /// pattern, with those values, builds exactly the subject.
    fn collapse(
        &mut self,
        whole: &Pattern,
        arguments: &[Pattern],
        s: Expr,
        next: &mut Next<'_, 'c, 'w>,
    ) -> Result<bool, Error> {
        let variables = self.variables;
        let mut mandatory = arguments
            .iter()
            .enumerate()
            .filter(|(_, p)| !pattern::optional(p, variables));
        let (Some((kept, _)), None) = (mandatory.next(), mandatory.next()) else {
            return Ok(false);
        };
        self.defaults(arguments, kept, 0, &mut |m| {
            m.match_one(&arguments[kept], s, &mut |m| {
                if m.instantiate(whole)? != s {
                    return Ok(false);
                }
                next(m)
            })
        })
    }

    /// Binds every optional argument but `kept`, from `index` on, to its
    /// default.
    fn defaults(
        &mut self,
        arguments: &[Pattern],
        kept: usize,
        index: usize,
        next: &mut Next<'_, 'c, 'w>,
    ) -> Result<bool, Error> {
        match arguments.get(index) {
            None => next(self),
            Some(_) if index == kept => self.defaults(arguments, kept, index + 1, next),
            Some(Pattern::Variable(variable)) => {
                let variable = *variable;
                self.bind_default(variable, &mut |m| {
                    m.defaults(arguments, kept, index + 1, &mut *next)
                })
            }
            Some(_) => Ok(false),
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

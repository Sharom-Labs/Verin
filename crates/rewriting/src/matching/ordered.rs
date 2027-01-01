//! Ordered matching is depth-first, but a sibling is never a Rust continuation.
//! A choice saves a link into the agenda and a mark in the binding undo log.
//! The independent commutative search still calls back once per alternative.
use super::{CallKind, Matcher, Next, Pattern, pattern};
use verin_kernel::{BuiltinFunction, Error, Expr, FunctionId, NodeView};

#[derive(Clone, Copy)]
enum Step<'a> {
    Match(&'a Pattern, Expr),
    Sequence(&'a [Pattern], &'a [Expr], Option<FunctionId>),
    Take {
        slot: u32,
        rest: &'a [Pattern],
        items: &'a [Expr],
        head: Option<FunctionId>,
        count: usize,
        max: usize,
    },
    Default(u32),
    Verify(&'a Pattern, Expr),
    Collapse(&'a Pattern, &'a [Pattern], usize, Expr),
}

#[derive(Clone, Copy, Default)]
struct Mark {
    top: Option<usize>,
    len: usize,
    bound: usize,
}

#[derive(Default)]
struct Agenda<'a> {
    steps: Vec<(Step<'a>, Option<usize>)>,
    top: Option<usize>,
    choices: Vec<(Mark, Step<'a>)>,
    undo: Vec<usize>,
}

impl<'a> Agenda<'a> {
    fn push(&mut self, step: Step<'a>) {
        self.steps.push((step, self.top));
        self.top = Some(self.steps.len() - 1);
    }
    fn mark(&self) -> Mark {
        Mark {
            top: self.top,
            len: self.steps.len(),
            bound: self.undo.len(),
        }
    }
    fn alternative(&mut self, step: Step<'a>) {
        self.choices.push((self.mark(), step));
    }
    fn restore(&mut self, mark: Mark, m: &mut Matcher<'_, '_>) {
        self.top = mark.top;
        self.steps.truncate(mark.len);
        for slot in self.undo.drain(mark.bound..) {
            m.bindings[slot] = None;
        }
    }
    fn bind(
        &mut self,
        m: &mut Matcher<'_, '_>,
        slot: u32,
        value: Expr,
        default: bool,
    ) -> Result<bool, Error> {
        let index = slot as usize;
        if let Some(old) = m.bindings[index] {
            return Ok(old == value);
        }
        if !default && !m.admits(slot, value)? {
            return Ok(false);
        }
        m.bindings[index] = Some(value);
        self.undo.push(index);
        Ok(true)
    }

    fn run<'c, 'w: 'a>(
        &mut self,
        m: &mut Matcher<'c, 'w>,
        next: &mut Next<'_, 'c, 'w>,
    ) -> Result<bool, Error> {
        let start = self.mark();
        let base = self.choices.len();
        let result = (|| loop {
            m.tick()?;
            if let Some(index) = self.top {
                let (step, tail) = self.steps[index];
                self.top = tail;
                if let Step::Match(
                    p @ Pattern::Call {
                        kind: CallKind::Commutative | CallKind::AssociativeCommutative,
                        ..
                    },
                    s,
                ) = step
                {
                    if m.match_one(p, s, &mut |m| self.run(m, next))? {
                        return Ok(true);
                    }
                } else if self.advance(m, step)? {
                    continue;
                }
            } else if next(m)? {
                return Ok(true);
            }
            if self.choices.len() == base {
                return Ok(false);
            }
            let (mark, step) = self.choices.pop().unwrap();
            self.restore(mark, m);
            self.push(step);
        })();
        self.restore(start, m);
        self.choices.truncate(base);
        result
    }

    fn advance<'w: 'a>(&mut self, m: &mut Matcher<'_, 'w>, step: Step<'a>) -> Result<bool, Error> {
        use Step::*;
        match step {
            Match(Pattern::Literal(e), s) => return Ok(*e == s),
            Match(Pattern::Variable(slot), s) => return self.bind(m, *slot, s, false),
            Match(Pattern::Apply { head, arguments }, s) => {
                let NodeView::Apply {
                    head: h,
                    arguments: items,
                } = m.ctx.view(s)?
                else {
                    return Ok(false);
                };
                self.push(Sequence(arguments, items, None));
                self.push(Match(head, h));
            }
            Match(
                p @ Pattern::Call {
                    function,
                    arguments,
                    kind,
                },
                s,
            ) => {
                // With nothing to leave out the call must be there itself.
                if *kind != CallKind::SequenceOrdered && arguments.len() > 1 {
                    let mut required = arguments
                        .iter()
                        .enumerate()
                        .filter(|(_, p)| !pattern::optional(p, m.variables));
                    if let (Some((kept, _)), None) = (required.next(), required.next()) {
                        self.alternative(Collapse(p, arguments, kept, s));
                    }
                }
                let NodeView::Call {
                    function: f,
                    arguments: items,
                } = m.ctx.view(s)?
                else {
                    return Ok(false);
                };
                if f != *function || (*kind == CallKind::Ordered && arguments.len() != items.len())
                {
                    return Ok(false);
                }
                let head = (*kind == CallKind::AssociativeOrdered).then_some(f);
                if head.is_some() {
                    self.push(Verify(p, s));
                }
                self.push(Sequence(arguments, items, head));
            }
            Collapse(p, arguments, kept, s) => {
                self.push(Verify(p, s));
                self.push(Match(&arguments[kept], s));
                for (i, arg) in arguments.iter().enumerate().rev() {
                    if i != kept
                        && let Pattern::Variable(slot) = arg
                    {
                        self.push(Default(*slot));
                    }
                }
            }
            Verify(p, s) => return m.rebuilds(p, s),
            Default(slot) => {
                let Some(value) = m.variables[slot as usize].default else {
                    return Ok(false);
                };
                return self.bind(m, slot, value, true);
            }
            Sequence(patterns, items, head) => {
                let Some((p, rest)) = patterns.split_first() else {
                    return Ok(items.is_empty());
                };
                if let Pattern::Variable(slot) = p
                    && let Some(minimum) = head.map(|_| 1).or_else(|| m.sequence_minimum(p))
                {
                    let required = if head.is_some() {
                        pattern::mandatory(rest, m.variables)
                    } else {
                        rest.iter()
                            .map(|q| m.sequence_minimum(q).map_or(1, usize::from))
                            .sum()
                    };
                    let Some(max) = items.len().checked_sub(required) else {
                        return Ok(false);
                    };
                    let count = usize::from(minimum).max(if rest.is_empty() { max } else { 0 });
                    if head.is_some() && pattern::optional(p, m.variables) {
                        self.alternative(Take {
                            slot: *slot,
                            rest,
                            items,
                            head,
                            count: 0,
                            max: 0,
                        });
                    }
                    if count > max {
                        return Ok(false);
                    }
                    self.push(Take {
                        slot: *slot,
                        rest,
                        items,
                        head,
                        count,
                        max,
                    });
                } else {
                    let Some((&s, tail)) = items.split_first() else {
                        return Ok(false);
                    };
                    self.push(Sequence(rest, tail, head));
                    self.push(Match(p, s));
                }
            }
            Take {
                slot,
                rest,
                items,
                head,
                count,
                max,
            } => {
                if count < max {
                    self.alternative(Take {
                        slot,
                        rest,
                        items,
                        head,
                        count: count + 1,
                        max,
                    });
                }
                let (group, tail) = items.split_at(count);
                self.push(Sequence(rest, tail, head));
                let value = match (head, group) {
                    (Some(_), []) => {
                        self.push(Default(slot));
                        return Ok(true);
                    }
                    (Some(_), [one]) => *one,
                    (Some(f), _) => m.ctx.construct(f, group)?,
                    (None, _) => m.ctx.construct_builtin(BuiltinFunction::Tuple, group)?,
                };
                return self.bind(m, slot, value, false);
            }
        }
        Ok(true)
    }
}

impl<'c, 'w> Matcher<'c, 'w> {
    pub(super) fn ordered(
        &mut self,
        p: &Pattern,
        s: Expr,
        next: &mut Next<'_, 'c, 'w>,
    ) -> Result<bool, Error> {
        let mut agenda = Agenda::default();
        agenda.push(Step::Match(p, s));
        agenda.run(self, next)
    }
}

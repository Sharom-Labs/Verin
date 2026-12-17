//! `replace_matching`: applying a rule set throughout an expression.

use std::collections::HashMap;

use cedar_kernel::{Ctx, Error, ErrorKind, Expr, NodeView, OperationId, Step, Value};

use crate::functions::Functions;
use crate::rule_set::{RuleSet, Signatures};

/// Where rewriting looks first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Order {
    /// Try the whole expression first; parts only where no rule fired (as
    /// Mathematica's `/.`). A rewritten part is not entered again in the
    /// same pass.
    Outermost,
    /// Rewrite the parts first, then try the rebuilt whole.
    Innermost,
}

#[derive(Clone, Copy, Debug)]
pub struct ReplaceOptions {
    /// Repeat passes until nothing changes (a fixed point).
    pub repeat: bool,
    /// The most rewrites in one call; more raises, naming the bound.
    pub maximum_steps: u64,
    pub order: Order,
}

impl Default for ReplaceOptions {
    fn default() -> ReplaceOptions {
        ReplaceOptions {
            repeat: false,
            maximum_steps: 10_000,
            order: Order::Outermost,
        }
    }
}

/// Applies `rules` throughout `e`: one pass, or passes until nothing
/// changes. Each applied rewrite is recorded as one step (citing the rule's
/// theorem for library rules) when recording is on.
pub fn replace_matching(
    ctx: &Ctx<'_>,
    e: Expr,
    rules: &RuleSet,
    options: ReplaceOptions,
) -> Result<Expr, Error> {
    let mut pass = Pass {
        ctx,
        rules,
        functions: Functions::of(ctx)?,
        options,
        steps: 0,
        operation: ctx.operation("replace_matching"),
        memo: HashMap::new(),
        signatures: Signatures::default(),
        candidates: Vec::new(),
    };
    let mut current = e;
    loop {
        pass.memo.clear();
        let next = pass.rewrite(current)?;
        if !options.repeat || next == current {
            return Ok(next);
        }
        current = next;
    }
}

struct Pass<'r, 'c, 'w> {
    ctx: &'c Ctx<'w>,
    rules: &'r RuleSet,
    functions: Functions,
    options: ReplaceOptions,
    steps: u64,
    operation: Option<OperationId>,
    memo: HashMap<Expr, Expr>,
    signatures: Signatures,
    candidates: Vec<u32>,
}

impl Pass<'_, '_, '_> {
    fn rewrite(&mut self, e: Expr) -> Result<Expr, Error> {
        if let Some(&done) = self.memo.get(&e) {
            return Ok(done);
        }
        self.ctx.check()?;
        let e_forced = self.ctx.force(e)?;
        let (value, guards) = match self.ctx.view(e_forced)? {
            NodeView::Guarded { value, conditions } => (value, conditions),
            _ => (e_forced, &[][..]),
        };
        let result = match self.options.order {
            Order::Outermost => match self.try_at(value)? {
                Some(output) => output,
                None => self.descend(value)?,
            },
            Order::Innermost => {
                let rebuilt = self.descend(value)?;
                self.try_at(rebuilt)?.unwrap_or(rebuilt)
            }
        };
        let result = if guards.is_empty() {
            result
        } else {
            self.ctx.guarded(result, guards)?
        };
        self.memo.insert(e, result);
        Ok(result)
    }

    fn try_at(&mut self, subject: Expr) -> Result<Option<Expr>, Error> {
        let Some(rewrite) = self.rules.rewrite_with(
            self.ctx,
            subject,
            &mut self.signatures,
            &mut self.candidates,
        )?
        else {
            return Ok(None);
        };
        self.steps += 1;
        if self.steps > self.options.maximum_steps {
            return Err(Error::new(
                ErrorKind::InvalidArgument {
                    parameter: "maximum_steps".into(),
                },
                format!(
                    "rewriting took more than {} steps without finishing; a rule may undo another or grow without end; raise maximum_steps if it is expected to finish",
                    self.options.maximum_steps
                ),
            ));
        }
        if let Some(operation) = self.operation {
            let entry = self.rules.entry(rewrite.rule);
            self.ctx.record(|| Step {
                operation,
                inputs: vec![Value::Expr(subject), Value::Expr(entry.rule)],
                output: Value::Expr(rewrite.output),
                rule: entry.theorem.clone(),
                certificate: None,
            });
        }
        Ok(Some(rewrite.output))
    }

    /// Rewrites the parts of `e` and rebuilds it. Rules and placeholders
    /// are not entered: their insides are bound by them.
    fn descend(&mut self, e: Expr) -> Result<Expr, Error> {
        match self.ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } => {
                if function == self.functions.rule || function == self.functions.pattern_variable {
                    return Ok(e);
                }
                let mut changed = false;
                let mut new = Vec::with_capacity(arguments.len());
                for &argument in arguments {
                    let value = self.rewrite(argument)?;
                    changed |= value != argument;
                    new.push(value);
                }
                if changed {
                    self.ctx.construct(function, &new)
                } else {
                    Ok(e)
                }
            }
            NodeView::Apply { head, arguments } => {
                let new_head = self.rewrite(head)?;
                let mut changed = new_head != head;
                let mut new = Vec::with_capacity(arguments.len());
                for &argument in arguments {
                    let value = self.rewrite(argument)?;
                    changed |= value != argument;
                    new.push(value);
                }
                if changed {
                    self.ctx.apply(new_head, &new)
                } else {
                    Ok(e)
                }
            }
            _ => Ok(e),
        }
    }
}

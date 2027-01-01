//! `replace_matching`: applying a rule set throughout an expression.

use verin_kernel::{
    ArgumentScope, BuiltinFunction, Ctx, Decorations, Error, ErrorKind, Expr, IdMap, IdSet,
    NodeView, OperationId, Step, SymbolOptions, SymbolScope, Value,
};

use crate::functions::Functions;
use crate::rule_set::{RuleSet, Signatures};
use crate::structure::substitute;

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
        memo: IdMap::default(),
        signatures: Signatures::default(),
        candidates: Vec::new(),
        mentioned: None,
        renamed: 0,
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
    memo: IdMap<Expr, Expr>,
    signatures: Signatures,
    candidates: Vec<u32>,
    /// The symbols the rules mention, once a call that binds symbols has been met.
    mentioned: Option<IdSet<Expr>>,
    /// How many bound symbols were renamed, to name the next one.
    renamed: u32,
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
                // A rewritten part may bring conditions, which move out of
                // the rebuilt call: a pattern matches the call itself.
                match self.ctx.view(rebuilt)? {
                    NodeView::Guarded { value, conditions } => match self.try_at(value)? {
                        Some(output) => self.ctx.guarded(output, conditions)?,
                        None => rebuilt,
                    },
                    _ => self.try_at(rebuilt)?.unwrap_or(rebuilt),
                }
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
                if function == self.functions.rule || self.functions.is_placeholder(function) {
                    return Ok(e);
                }
                if let Some(scope) = self.ctx.symbol_scope(function, arguments)? {
                    let mut new = Vec::with_capacity(arguments.len());
                    for (index, &argument) in arguments.iter().enumerate() {
                        new.push(match scope.argument(index) {
                            ArgumentScope::Names => self.names(argument, scope)?,
                            ArgumentScope::Inside => self.inside(argument, scope)?,
                            ArgumentScope::Outside => self.rewrite(argument)?,
                        });
                    }
                    return if new == arguments {
                        Ok(e)
                    } else {
                        self.ctx.construct(function, &new)
                    };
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

    /// Rewrites what stands in the place of bound symbols: a symbol is a
    /// name and stays, anything else (`f(t)` as an unknown) is a part.
    fn names(&mut self, e: Expr, scope: SymbolScope<'_>) -> Result<Expr, Error> {
        let ctx = self.ctx;
        match ctx.view(e)? {
            NodeView::Symbol(_) => Ok(e),
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Tuple.id() => {
                let mut new = Vec::with_capacity(arguments.len());
                for &entry in arguments {
                    new.push(match ctx.view(entry)? {
                        NodeView::Symbol(_) => entry,
                        _ => self.inside(entry, scope)?,
                    });
                }
                if new == arguments {
                    Ok(e)
                } else {
                    ctx.construct(function, &new)
                }
            }
            _ => self.inside(e, scope),
        }
    }

    /// A name for a bound symbol meanwhile. Names are counted from the top,
    /// away from the numbers of `as_equation`. An earlier rewriting in this
    /// invocation may have used one for a symbol of another domain; then the
    /// next one serves.
    fn fresh(&mut self, decorations: Decorations, domain: Option<Expr>) -> Result<Expr, Error> {
        loop {
            self.ctx.check()?;
            let options = SymbolOptions {
                decorations: decorations.clone(),
                domain,
            };
            let index = u32::MAX - self.renamed;
            self.renamed += 1;
            match self.ctx.fresh_symbol(index, options) {
                Err(error) if matches!(error.kind, ErrorKind::NameConflict { .. }) => {}
                result => return result,
            }
        }
    }

    /// Rewrites an argument that symbols are bound in. A symbol in a rule
    /// is the free one, so where a rule mentions a bound symbol the bound
    /// one takes another name meanwhile: the rule neither matches it nor is
    /// captured.
    fn inside(&mut self, body: Expr, scope: SymbolScope<'_>) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let bound = scope.bound();
        let mentioned = match self.mentioned.take() {
            Some(mentioned) => mentioned,
            None => self.rules.free_symbols(ctx)?,
        };
        let clashing: Vec<Expr> = bound
            .iter()
            .copied()
            .filter(|symbol| mentioned.contains(symbol))
            .collect();
        self.mentioned = Some(mentioned);
        if clashing.is_empty() {
            return self.rewrite(body);
        }
        let mut there = Vec::with_capacity(clashing.len());
        let mut back = Vec::with_capacity(clashing.len());
        for symbol in clashing {
            let NodeView::Symbol(id) = ctx.view(symbol)? else {
                continue;
            };
            let definition = ctx.symbol_definition(id)?;
            let fresh = self.fresh(definition.decorations.clone(), definition.domain)?;
            there.push((symbol, fresh));
            back.push((fresh, symbol));
        }
        let renamed = substitute(ctx, body, &there)?;
        let rewritten = self.rewrite(renamed)?;
        if rewritten == renamed {
            return Ok(body);
        }
        let mut free = IdSet::default();
        ctx.collect_free_symbols(rewritten, &mut free)?;
        if there.iter().any(|(symbol, _)| free.contains(symbol)) {
            return Err(Error::new(
                ErrorKind::InvalidArgument {
                    parameter: "rules".into(),
                },
                "a rule would put a symbol where a call such as for_all or limit binds it; rename the bound symbol first",
            ));
        }
        substitute(ctx, rewritten, &back)
    }
}

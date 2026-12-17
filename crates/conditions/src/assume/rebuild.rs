//! Rebuilds the parts of an expression that mention an assumed expression,
//! bottom up through construction, so rules run again on the facts in
//! effect.

use std::collections::{HashMap, HashSet};

use cedar_kernel::{Ctx, Error, Expr, NodeView};

pub(crate) struct Rebuild<'k> {
    keys: &'k HashSet<Expr>,
    mentions: HashMap<Expr, bool>,
    done: HashMap<Expr, Expr>,
}

impl<'k> Rebuild<'k> {
    pub fn new(keys: &'k HashSet<Expr>) -> Rebuild<'k> {
        Rebuild {
            keys,
            mentions: HashMap::new(),
            done: HashMap::new(),
        }
    }

    /// Whether `e` contains an assumed expression where a rebuild can reach
    /// it. Functions that hold their arguments (`hold`, `tuple`, and the
    /// binders `for_all` and `exists`) are not entered: a bound variable is
    /// not the free symbol the condition is about, and a hold keeps its
    /// contents as written.
    fn mentions(&mut self, ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
        if let Some(&known) = self.mentions.get(&e) {
            return Ok(known);
        }
        let mut found = self.keys.contains(&e);
        if !found {
            for child in reachable_children(ctx, e)? {
                if self.mentions(ctx, child)? {
                    found = true;
                    break;
                }
            }
        }
        self.mentions.insert(e, found);
        Ok(found)
    }

    /// `e` rebuilt, or `e` itself where nothing it contains is assumed.
    pub fn run(&mut self, ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
        if !self.mentions(ctx, e)? {
            return Ok(e);
        }
        if let Some(&done) = self.done.get(&e) {
            return Ok(done);
        }
        ctx.check()?;
        let rebuilt = match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } if !holds_arguments(ctx, function) => {
                let arguments = self.all(ctx, arguments)?;
                // Even with unchanged arguments, the rule may now fire.
                ctx.construct(function, &arguments)?
            }
            NodeView::Apply { head, arguments } => {
                let head = self.run(ctx, head)?;
                let arguments = self.all(ctx, arguments)?;
                ctx.apply(head, &arguments)?
            }
            NodeView::Lambda { arity, body } => {
                let body = self.run(ctx, body)?;
                ctx.lambda(arity, body)?
            }
            NodeView::Guarded { value, conditions } => {
                let value = self.run(ctx, value)?;
                let conditions = self.all(ctx, conditions)?;
                ctx.guarded(value, &conditions)?
            }
            _ => e,
        };
        self.done.insert(e, rebuilt);
        Ok(rebuilt)
    }

    fn all(&mut self, ctx: &Ctx<'_>, items: &[Expr]) -> Result<Vec<Expr>, Error> {
        items.iter().map(|&item| self.run(ctx, item)).collect()
    }
}

fn holds_arguments(ctx: &Ctx<'_>, function: cedar_kernel::FunctionId) -> bool {
    ctx.registry()
        .function_descriptor(function)
        .is_none_or(|descriptor| descriptor.properties.holds_arguments)
}

fn reachable_children(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<Expr>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if !holds_arguments(ctx, function) => arguments.to_vec(),
        NodeView::Apply { head, arguments } => {
            let mut children = vec![head];
            children.extend_from_slice(arguments);
            children
        }
        NodeView::Lambda { body, .. } => vec![body],
        NodeView::Guarded { value, conditions } => {
            let mut children = vec![value];
            children.extend_from_slice(conditions);
            children
        }
        _ => Vec::new(),
    })
}

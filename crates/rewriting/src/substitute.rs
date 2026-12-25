//! Rebuilding an expression with its placeholders replaced.

use verin_kernel::{Ctx, Error, Expr, FactBits, IdMap, NodeView, bound_symbols};

use crate::functions::Functions;

/// Where a placeholder stands in the expression being rebuilt.
#[derive(Default)]
pub(crate) struct Place {
    /// How many slots the lambdas around it bind.
    pub(crate) depth: u32,
    /// The symbols the quantifiers around it bind, already rebuilt.
    pub(crate) bound: Vec<Expr>,
}

type Replace<'a> = &'a mut dyn FnMut(Expr, &Place) -> Result<Option<Expr>, Error>;

/// Replaces every placeholder node `p` in `e` by `replace(p, place)` (or
/// leaves it when that is `None`), rebuilding through construction bottom
/// up. Only parts that contain a placeholder are visited.
pub(crate) fn replace_placeholders(
    ctx: &Ctx<'_>,
    functions: Functions,
    e: Expr,
    replace: Replace<'_>,
) -> Result<Expr, Error> {
    Rebuild {
        ctx,
        functions,
        replace,
        place: Place::default(),
        memo: IdMap::default(),
    }
    .walk(e)
}

struct Rebuild<'a, 'c, 'w> {
    ctx: &'c Ctx<'w>,
    functions: Functions,
    replace: Replace<'a>,
    place: Place,
    /// The parts rebuilt at the current place.
    memo: IdMap<Expr, Expr>,
}

impl Rebuild<'_, '_, '_> {
    fn walk(&mut self, e: Expr) -> Result<Expr, Error> {
        let ctx = self.ctx;
        if !ctx.facts(e)?.bits.contains(FactBits::HAS_PATTERN_VARIABLE) {
            return Ok(e);
        }
        if let Some(&done) = self.memo.get(&e) {
            return Ok(done);
        }
        let result = match ctx.view(e)? {
            NodeView::Call { function, .. } if self.functions.is_placeholder(function) => {
                (self.replace)(e, &self.place)?.unwrap_or(e)
            }
            NodeView::Call {
                function,
                arguments,
            } => {
                let new = if let Some((body, bound)) = bound_symbols(function, arguments) {
                    let mut new = self.all(bound)?;
                    let outer = self.place.bound.len();
                    self.place.bound.extend_from_slice(&new);
                    let body = self.inside(body);
                    self.place.bound.truncate(outer);
                    new.push(body?);
                    new
                } else {
                    self.all(arguments)?
                };
                if new == arguments {
                    e
                } else {
                    ctx.construct(function, &new)?
                }
            }
            NodeView::Apply { head, arguments } => {
                let head = self.walk(head)?;
                ctx.apply(head, &self.all(arguments)?)?
            }
            NodeView::Guarded { value, conditions } => {
                let value = self.walk(value)?;
                let mut new = Vec::with_capacity(conditions.len());
                for &condition in conditions {
                    new.push(self.walk(condition)?);
                }
                ctx.guarded(value, &new)?
            }
            NodeView::Lambda { arity, body } => {
                self.place.depth += arity;
                let body = self.inside(body);
                self.place.depth -= arity;
                ctx.lambda(arity, body?)?
            }
            _ => e,
        };
        self.memo.insert(e, result);
        Ok(result)
    }

    /// Rebuilds `body` at the current place, one binder further in than the
    /// parts remembered so far.
    fn inside(&mut self, body: Expr) -> Result<Expr, Error> {
        let outer = std::mem::take(&mut self.memo);
        let result = self.walk(body);
        self.memo = outer;
        result
    }

    fn all(&mut self, arguments: &[Expr]) -> Result<Vec<Expr>, Error> {
        let mut new = Vec::with_capacity(arguments.len());
        for &argument in arguments {
            let value = self.walk(argument)?;
            extend_argument(self.ctx, self.functions, argument, value, &mut new)?;
        }
        Ok(new)
    }
}

/// Instantiating a sequence replaces it by its bound tuple, then splices
/// that tuple into the surrounding argument list. Renaming a placeholder
/// for a rule returns another placeholder and does not invoke splicing.
fn extend_argument(
    ctx: &Ctx<'_>,
    functions: Functions,
    argument: Expr,
    value: Expr,
    out: &mut Vec<Expr>,
) -> Result<(), Error> {
    if matches!(ctx.view(argument)?, NodeView::Call { function, .. } if function == functions.sequence_pattern_variable)
        && let NodeView::Call {
            function,
            arguments,
        } = ctx.view(value)?
        && function == verin_kernel::BuiltinFunction::Tuple.id()
    {
        out.extend_from_slice(arguments);
    } else {
        out.push(value);
    }
    Ok(())
}

/// Every placeholder node in `e`, in first-occurrence order of a preorder
/// walk (arguments in their stored order).
pub(crate) fn placeholders(
    ctx: &Ctx<'_>,
    functions: Functions,
    e: Expr,
) -> Result<Vec<Expr>, Error> {
    let mut found = Vec::new();
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        if !ctx.facts(e)?.bits.contains(FactBits::HAS_PATTERN_VARIABLE) {
            continue;
        }
        let children: &[Expr] = match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } => {
                if functions.is_placeholder(function) {
                    if !found.contains(&e) {
                        found.push(e);
                    }
                    continue;
                }
                arguments
            }
            NodeView::Apply { head, arguments } => {
                stack.extend(arguments.iter().rev());
                stack.push(head);
                continue;
            }
            NodeView::Guarded { value, conditions } => {
                stack.extend(conditions.iter().rev());
                stack.push(value);
                continue;
            }
            NodeView::Lambda { body, .. } => {
                stack.push(body);
                continue;
            }
            _ => continue,
        };
        stack.extend(children.iter().rev());
    }
    Ok(found)
}

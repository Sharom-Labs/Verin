//! Rebuilding an expression with its placeholders replaced.

use verin_kernel::{ArgumentScope, Ctx, Error, Expr, FactBits, IdMap, NodeView, SymbolScope};

use crate::functions::Functions;

/// Where a placeholder stands in the expression being rebuilt.
#[derive(Clone, Default, PartialEq, Eq)]
pub(crate) struct Place {
    /// How many slots the lambdas around it bind.
    pub(crate) depth: u32,
    /// The symbols the calls around it bind.
    pub(crate) bound: Vec<Bound>,
    /// It stands where a call names the symbols it binds.
    pub(crate) names: bool,
}

/// A symbol bound around a placeholder, already rebuilt.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Bound {
    pub(crate) symbol: Expr,
    /// The expression names the symbol itself. Otherwise a placeholder
    /// stands there: what it matched was chosen as the bound symbol.
    pub(crate) literal: bool,
}

type Replace<'a> = &'a mut dyn FnMut(Expr, &Place) -> Result<Option<Expr>, Error>;

/// Replaces every placeholder node `p` in `e` by `replace(p, place)` (or
/// leaves it when that is `None`), rebuilding through construction bottom
/// up. Only parts that contain a placeholder are visited, each once for
/// every distinct place it stands in.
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
        outside: Place::default(),
        inside: Vec::new(),
        memo: IdMap::default(),
    }
    .walk(e, 0)
}

struct Rebuild<'a, 'c, 'w> {
    ctx: &'c Ctx<'w>,
    functions: Functions,
    replace: Replace<'a>,
    outside: Place,
    /// The places under binders met so far, numbered from 1.
    inside: Vec<Place>,
    /// The parts rebuilt, by place.
    memo: IdMap<(Expr, u32), Expr>,
}

impl Rebuild<'_, '_, '_> {
    fn walk(&mut self, e: Expr, place: u32) -> Result<Expr, Error> {
        let ctx = self.ctx;
        if !ctx.facts(e)?.bits.contains(FactBits::HAS_PATTERN_VARIABLE) {
            return Ok(e);
        }
        if let Some(&done) = self.memo.get(&(e, place)) {
            return Ok(done);
        }
        if self.memo.len().is_multiple_of(256) {
            ctx.check()?;
        }
        let result = match ctx.view(e)? {
            NodeView::Call { function, .. } if self.functions.is_placeholder(function) => {
                let place = match place {
                    0 => &self.outside,
                    _ => &self.inside[place as usize - 1],
                };
                (self.replace)(e, place)?.unwrap_or(e)
            }
            NodeView::Call {
                function,
                arguments,
            } => {
                let new = match ctx.symbol_scope(function, arguments)? {
                    Some(scope) => self.scoped(scope, arguments, place)?,
                    None => self.all(arguments, place)?,
                };
                if new == arguments {
                    e
                } else {
                    ctx.construct(function, &new)?
                }
            }
            NodeView::Apply { head, arguments } => {
                let head = self.walk(head, place)?;
                ctx.apply(head, &self.all(arguments, place)?)?
            }
            NodeView::Guarded { value, conditions } => {
                let value = self.walk(value, place)?;
                let mut new = Vec::with_capacity(conditions.len());
                for &condition in conditions {
                    new.push(self.walk(condition, place)?);
                }
                ctx.guarded(value, &new)?
            }
            NodeView::Lambda { arity, body } => {
                let mut inner = self.at(place).clone();
                inner.depth += arity;
                let inner = self.place(inner);
                ctx.lambda(arity, self.walk(body, inner)?)?
            }
            _ => e,
        };
        self.memo.insert((e, place), result);
        Ok(result)
    }

    fn at(&self, place: u32) -> &Place {
        match place {
            0 => &self.outside,
            _ => &self.inside[place as usize - 1],
        }
    }

    /// The number of a place, new or met before.
    fn place(&mut self, place: Place) -> u32 {
        let known = self.inside.iter().position(|known| *known == place);
        let index = known.unwrap_or_else(|| {
            self.inside.push(place);
            self.inside.len() - 1
        });
        index as u32 + 1
    }

    /// The arguments of a call that binds symbols.
    fn scoped(
        &mut self,
        scope: SymbolScope<'_>,
        arguments: &[Expr],
        place: u32,
    ) -> Result<Vec<Expr>, Error> {
        let naming = self.place(Place {
            names: true,
            ..self.at(place).clone()
        });
        let mut inner = self.at(place).clone();
        for &entry in scope.bound() {
            let new = self.walk(entry, naming)?;
            let mut symbols = Vec::new();
            extend_argument(self.ctx, self.functions, entry, new, &mut symbols)?;
            for symbol in symbols {
                if matches!(self.ctx.view(symbol)?, NodeView::Symbol(_)) {
                    inner.bound.retain(|bound| bound.symbol != symbol);
                    let literal = symbol == entry;
                    inner.bound.push(Bound { symbol, literal });
                }
            }
        }
        let inner = self.place(inner);
        let mut new = Vec::with_capacity(arguments.len());
        for (index, &argument) in arguments.iter().enumerate() {
            let place = match scope.argument(index) {
                ArgumentScope::Names => naming,
                ArgumentScope::Inside => inner,
                ArgumentScope::Outside => place,
            };
            let value = self.walk(argument, place)?;
            extend_argument(self.ctx, self.functions, argument, value, &mut new)?;
        }
        Ok(new)
    }

    fn all(&mut self, arguments: &[Expr], place: u32) -> Result<Vec<Expr>, Error> {
        let mut new = Vec::with_capacity(arguments.len());
        for &argument in arguments {
            let value = self.walk(argument, place)?;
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

//! Putting what a pattern matched into the other parts of its rule.
//!
//! A symbol means one thing where a call binds it and another outside, so
//! what a placeholder matched under a quantifier over `x` is about that
//! `x`. A binding keeps its meaning wherever the rule puts it, or the rule
//! does not apply.

use verin_kernel::{ArgumentScope, BuiltinFunction, Ctx, Error, ErrorKind, Expr, IdSet, NodeView};

use crate::functions::Functions;
use crate::substitute::{Bound, replace_placeholders};
use crate::variable;

/// For each placeholder, what the pattern binds around each of its
/// occurrences: symbols, or the placeholders that stand for them. Empty for
/// a pattern that binds no symbols.
#[derive(Default)]
pub(super) struct Scopes(Vec<Vec<Vec<Expr>>>);

impl Scopes {
    pub(super) fn of(
        ctx: &Ctx<'_>,
        functions: Functions,
        pattern: Expr,
        arity: usize,
    ) -> Result<Scopes, Error> {
        let mut around = vec![Vec::new(); arity];
        let mut named = vec![Vec::new(); arity];
        let mut seen: Vec<(Expr, Vec<Expr>)> = Vec::new();
        let mut stack = vec![(pattern, Vec::new())];
        while let Some((e, bound)) = stack.pop() {
            if let Some(index) = variable::read(ctx, functions, e).and_then(|p| p.slot(ctx)) {
                let occurrences: &mut Vec<Vec<Expr>> = &mut around[index as usize];
                if !occurrences.contains(&bound) {
                    occurrences.push(bound);
                }
                continue;
            }
            let entry = (e, bound);
            if seen.contains(&entry) {
                continue;
            }
            ctx.check()?;
            let (e, bound) = entry.clone();
            seen.push(entry);
            match ctx.view(e)? {
                NodeView::Call {
                    function,
                    arguments,
                } => {
                    let Some(scope) = ctx.symbol_scope(function, arguments)? else {
                        stack.extend(arguments.iter().map(|&part| (part, bound.clone())));
                        continue;
                    };
                    let mut inner = bound.clone();
                    for &entry in scope.bound() {
                        let index = variable::read(ctx, functions, entry).and_then(|p| p.slot(ctx));
                        if let Some(index) = index {
                            named[index as usize] = vec![vec![entry]];
                        } else if !matches!(ctx.view(entry)?, NodeView::Symbol(_)) {
                            stack.push((entry, bound.clone()));
                            continue;
                        }
                        if !inner.contains(&entry) {
                            inner.push(entry);
                        }
                    }
                    for (index, &part) in arguments.iter().enumerate() {
                        match scope.argument(index) {
                            ArgumentScope::Names => {}
                            ArgumentScope::Inside => stack.push((part, inner.clone())),
                            ArgumentScope::Outside => stack.push((part, bound.clone())),
                        }
                    }
                }
                NodeView::Apply { head, arguments } => {
                    let parts = std::iter::once(&head).chain(arguments);
                    stack.extend(parts.map(|&part| (part, bound.clone())));
                }
                _ => {}
            }
        }
        // A placeholder that only names a bound symbol matched that symbol.
        for (around, named) in around.iter_mut().zip(named) {
            if around.is_empty() {
                *around = named;
            }
        }
        Ok(Scopes(around))
    }
}

/// Whether the pattern binds a symbol around the occurrences of a
/// placeholder.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Around {
    None,
    Some,
    All,
}

/// What the placeholders of a rule matched, by number.
pub(super) struct Bindings<'a, 'w> {
    ctx: &'a Ctx<'w>,
    functions: Functions,
    scopes: &'a Scopes,
    values: &'a [Expr],
    /// The free symbols of each value, once needed.
    free: Vec<Option<IdSet<Expr>>>,
}

impl<'a, 'w> Bindings<'a, 'w> {
    pub(super) fn new(
        ctx: &'a Ctx<'w>,
        functions: Functions,
        scopes: &'a Scopes,
        values: &'a [Expr],
    ) -> Bindings<'a, 'w> {
        Bindings {
            ctx,
            functions,
            scopes,
            values,
            free: Vec::new(),
        }
    }

    /// Whether each binding means the same at every occurrence of its
    /// placeholder. In `f(x) = 1 ∧ exists(x, f(x) = 0)` the two `f(x)` are
    /// about different `x`, so `a = 1 ∧ exists(n, a = 0)` does not match.
    pub(super) fn consistent(&mut self) -> Result<bool, Error> {
        let scopes = self.scopes;
        for (index, occurrences) in scopes.0.iter().enumerate() {
            if occurrences.len() < 2 {
                continue;
            }
            for symbol in self.bound_around(index)? {
                if self.around(index, symbol)? == Around::Some
                    && self.free(index)?.contains(&symbol)
                {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// `e`, a part of the rule, with the bindings put in. Raises where `e`
    /// itself binds a symbol that a binding mentions from outside.
    pub(super) fn put_in(&mut self, e: Expr) -> Result<Expr, Error> {
        self.rebuild(e).map(|(e, _)| e)
    }

    /// The same for what the rule puts in place of the pattern, or `None`
    /// where a binding would leave the scope of a symbol it mentions.
    pub(super) fn replacement(&mut self, e: Expr) -> Result<Option<Expr>, Error> {
        if self.scopes.0.is_empty() {
            return self.put_in(e).map(Some);
        }
        let (result, escapes) = self.rebuild(e)?;
        Ok((!escapes).then_some(result))
    }

    /// `e` with the bindings put in, and whether one left the scope of a
    /// symbol it mentions.
    fn rebuild(&mut self, e: Expr) -> Result<(Expr, bool), Error> {
        let (ctx, functions) = (self.ctx, self.functions);
        let mut escapes = false;
        let result = replace_placeholders(ctx, functions, e, &mut |p, place| {
            let Some(index) = variable::read(ctx, functions, p).and_then(|p| p.slot(ctx)) else {
                return Ok(None);
            };
            let index = index as usize;
            let Some(&binding) = self.values.get(index) else {
                return Ok(None);
            };
            if place.names && matches!(ctx.view(binding)?, NodeView::Symbol(_)) {
                return Ok(Some(binding));
            }
            for symbol in self.bound_around(index)? {
                escapes |= !place.bound.iter().any(|bound| bound.symbol == symbol)
                    && self.around(index, symbol)? == Around::All
                    && self.free(index)?.contains(&symbol);
            }
            for &Bound { symbol, literal } in &place.bound {
                if literal
                    && self.around(index, symbol)? != Around::All
                    && self.free(index)?.contains(&symbol)
                {
                    return Err(Error::new(
                        ErrorKind::InvalidArgument {
                            parameter: "rules".into(),
                        },
                        "a rule would put a part that mentions a symbol where a call such as for_all or limit binds it; rename the bound symbol first",
                    ));
                }
            }
            ctx.lift_slots(binding, place.depth).map(Some)
        });
        // Parts put in the wrong place may not fit together.
        if escapes {
            return Ok((e, true));
        }
        result.map(|e| (e, false))
    }

    fn free(&mut self, index: usize) -> Result<&IdSet<Expr>, Error> {
        if self.free.is_empty() {
            self.free.resize(self.values.len(), None);
        }
        let free = &mut self.free[index];
        if free.is_none() {
            let mut found = IdSet::default();
            self.ctx
                .collect_free_symbols(self.values[index], &mut found)?;
            *free = Some(found);
        }
        Ok(free.get_or_insert_default())
    }

    /// The symbols the pattern binds around placeholder `index` somewhere.
    fn bound_around(&self, index: usize) -> Result<Vec<Expr>, Error> {
        let mut symbols = Vec::new();
        for &entry in self.scopes.0.get(index).into_iter().flatten().flatten() {
            for &symbol in self.symbols(&entry)? {
                if !symbols.contains(&symbol) {
                    symbols.push(symbol);
                }
            }
        }
        Ok(symbols)
    }

    fn around(&self, index: usize, symbol: Expr) -> Result<Around, Error> {
        let Some(occurrences) = self.scopes.0.get(index) else {
            return Ok(Around::None);
        };
        let mut binding = 0;
        for bound in occurrences {
            for entry in bound {
                if self.symbols(entry)?.contains(&symbol) {
                    binding += 1;
                    break;
                }
            }
        }
        Ok(match binding {
            0 => Around::None,
            n if n == occurrences.len() => Around::All,
            _ => Around::Some,
        })
    }

    /// The symbols that `entry`, bound by the pattern, stands for.
    fn symbols<'s>(&'s self, entry: &'s Expr) -> Result<&'s [Expr], Error> {
        let index = variable::read(self.ctx, self.functions, *entry).and_then(|p| p.slot(self.ctx));
        let Some(value) = index.map_or(Some(entry), |index| self.values.get(index as usize)) else {
            return Ok(&[]);
        };
        Ok(match self.ctx.view(*value)? {
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Tuple.id() => arguments,
            _ => std::slice::from_ref(value),
        })
    }
}

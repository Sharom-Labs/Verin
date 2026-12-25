//! What the replacements do under calls that bind symbols.
//!
//! Inside `for_all(x, …)` or `limit(…, x, to)`, `x` is another symbol than
//! outside: a key that mentions it does not occur there, and a value that
//! mentions it may not be put there. Each distinct combination of these
//! effects is one scope with its own results, so a part shared by many
//! calls that all do the same to the replacements is rebuilt once.

use std::collections::HashMap;

use verin_kernel::{Ctx, Error, Expr, IdMap, IdSet, NodeView, SymbolScope};

use super::invalid;

/// What becomes of one key in a scope.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Key {
    /// It is replaced by its value.
    Replaced,
    /// It mentions a bound symbol: what looks like it is something else.
    Hidden,
    /// Its value would be captured: replacing it raises.
    Captured,
}

struct Scope {
    /// Empty outside of every call that binds symbols, where all are replaced.
    keys: Vec<Key>,
    captures: bool,
    /// The parts rebuilt here, and the replacements that hold here.
    memo: IdMap<Expr, Expr>,
}

pub(super) struct Scopes<'r, 'c, 'w> {
    ctx: &'c Ctx<'w>,
    replacements: &'r [(Expr, Expr)],
    /// The position of each key among the replacements.
    positions: IdMap<Expr, usize>,
    outside: Scope,
    /// The scopes made so far by a call, numbered from 1.
    inside: Vec<Scope>,
    known: HashMap<Vec<Key>, usize>,
    /// The free symbols of each key and of its value, once needed.
    free: Vec<[IdSet<Expr>; 2]>,
}

impl<'r, 'c, 'w> Scopes<'r, 'c, 'w> {
    pub(super) fn new(
        ctx: &'c Ctx<'w>,
        replacements: &'r [(Expr, Expr)],
        positions: IdMap<Expr, usize>,
    ) -> Scopes<'r, 'c, 'w> {
        Scopes {
            ctx,
            replacements,
            positions,
            outside: Scope {
                keys: Vec::new(),
                captures: false,
                memo: replacements.iter().copied().collect(),
            },
            inside: Vec::new(),
            known: HashMap::new(),
            free: Vec::new(),
        }
    }

    fn scope(&self, number: usize) -> &Scope {
        match number.checked_sub(1) {
            Some(index) => &self.inside[index],
            None => &self.outside,
        }
    }

    fn add(&mut self, keys: Vec<Key>) -> usize {
        let pairs = keys.iter().zip(self.replacements);
        self.inside.push(Scope {
            captures: keys.contains(&Key::Captured),
            memo: pairs
                .filter(|&(&key, _)| key == Key::Replaced)
                .map(|(_, &pair)| pair)
                .collect(),
            keys,
        });
        self.inside.len()
    }

    /// What `e` becomes, where that is known.
    pub(super) fn done(&self, e: Expr, scope: usize) -> Result<Option<Expr>, Error> {
        let here = self.scope(scope);
        match here.memo.get(&e) {
            Some(&done) => Ok(Some(done)),
            None if here.captures => self.replacement(e, scope),
            None => Ok(None),
        }
    }

    pub(super) fn finish(&mut self, e: Expr, scope: usize, result: Expr) {
        let scope = match scope.checked_sub(1) {
            Some(index) => &mut self.inside[index],
            None => &mut self.outside,
        };
        scope.memo.insert(e, result);
    }

    /// The value `e` is replaced by, if it is a key that occurs here.
    pub(super) fn replacement(&self, e: Expr, scope: usize) -> Result<Option<Expr>, Error> {
        let Some(&position) = self.positions.get(&e) else {
            return Ok(None);
        };
        let key = self.scope(scope).keys.get(position);
        match key.unwrap_or(&Key::Replaced) {
            Key::Replaced => Ok(Some(self.replacements[position].1)),
            Key::Hidden => Ok(None),
            Key::Captured => Err(captured()),
        }
    }

    /// The scope inside a call with these `arguments`, itself in `scope`.
    pub(super) fn enter(
        &mut self,
        scope: usize,
        binds: SymbolScope<'_>,
        arguments: &[Expr],
    ) -> Result<usize, Error> {
        if self.free.is_empty() {
            for &(key, value) in self.replacements {
                let mut free = [IdSet::default(), IdSet::default()];
                self.ctx.collect_free_symbols(key, &mut free[0])?;
                self.ctx.collect_free_symbols(value, &mut free[1])?;
                self.free.push(free);
            }
        }
        let here = match scope {
            0 => vec![Key::Replaced; self.replacements.len()],
            _ => self.scope(scope).keys.clone(),
        };
        let mut keys = here.clone();
        for &symbol in binds.bound() {
            if !matches!(self.ctx.view(symbol)?, NodeView::Symbol(_)) {
                continue;
            }
            if binds.depends_on_bound() {
                self.follow_variable(&mut keys, scope, symbol, binds, arguments)?;
                continue;
            }
            for (key, [here, value]) in keys.iter_mut().zip(&self.free) {
                if here.contains(&symbol) {
                    *key = Key::Hidden;
                } else if *key == Key::Replaced && value.contains(&symbol) {
                    *key = Key::Captured;
                }
            }
        }
        if keys == here {
            return Ok(scope);
        }
        if let Some(&known) = self.known.get(&keys) {
            return Ok(known);
        }
        let inner = self.add(keys.clone());
        self.known.insert(keys, inner);
        Ok(inner)
    }

    /// `integral(f, x)` is a function of the `x` outside, so `x` follows its
    /// replacement: to another symbol that nothing else in `f` means, since
    /// an integral that is not computed has no value at a point.
    fn follow_variable(
        &self,
        keys: &mut [Key],
        scope: usize,
        variable: Expr,
        binds: SymbolScope<'_>,
        arguments: &[Expr],
    ) -> Result<(), Error> {
        let new = self.replacement(variable, scope)?.unwrap_or(variable);
        if new != variable {
            match self.ctx.view(new)? {
                NodeView::Symbol(_) => {}
                NodeView::Slot(_) => return Ok(()),
                _ => {
                    return Err(invalid(
                        "an integral that is not computed has no value at a point: its variable can be replaced by another symbol only",
                    ));
                }
            }
            if self.replacement(new, scope)?.is_none() {
                for part in binds.inside(arguments) {
                    if self.ctx.has_free_symbol(part, new)? {
                        return Err(captured());
                    }
                }
            }
        }
        for (position, key) in keys.iter_mut().enumerate() {
            let [here, value] = &self.free[position];
            if self.replacements[position].0 == variable || *key != Key::Replaced {
                continue;
            }
            // `f(x)` replaced by `x²` holds for every x, in the integrand
            // too, as long as the variable keeps its name.
            let about = here.contains(&variable);
            if (about && new != variable) || (!about && value.contains(&new)) {
                *key = Key::Captured;
            }
        }
        Ok(())
    }
}

fn captured() -> Error {
    invalid(
        "a replacement value mentions a symbol that a call such as for_all or limit binds where it would be put; rename the bound symbol first",
    )
}

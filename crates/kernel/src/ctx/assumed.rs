//! Facts under attached conditions: a scoped view used while `.assume`
//! rebuilds an expression.
//!
//! Stored facts never depend on conditions: they are computed once, when a
//! node is interned, and hold everywhere the node is defined. A condition
//! such as `t >= 0` is only true under a guard, so the facts it implies
//! cannot be stored on `t`. Instead the crate that interprets conditions
//! hands the kernel the facts they imply for some expressions, and runs a
//! rebuild inside [`Ctx::with_assumed_facts`]. In that scope
//! [`Ctx::facts`] answers with the stored facts joined with the assumed
//! ones, and recomputes (with each function's facts rule) the facts of every
//! node above an assumed expression, so construction rules see exactly what
//! they would see had the facts been declared up front. Everything the scope
//! interns, pending results it forces, and symbols it defines are computed
//! without the assumed facts.

use std::borrow::Cow;
use std::sync::{Arc, Mutex};

use crate::node::Node;
use crate::{Ctx, Error, Expr, Facts, IdMap, IdSet};

/// The assumed facts in effect and the facts derived from them so far.
pub(crate) struct AssumedScope {
    given: IdMap<Expr, Facts>,
    /// `None`: the node's facts do not depend on any assumed fact.
    derived: Mutex<IdMap<Expr, Option<Facts>>>,
}

impl<'w> Ctx<'w> {
    /// Runs `body` with `facts` assumed: each entry says that the expression
    /// has (at least) these facts. Inside, [`facts`](Self::facts) joins them
    /// with stored facts and propagates them upward through facts rules.
    ///
    /// The caller is responsible for soundness: it must attach the
    /// conditions that imply these facts as guards on everything it returns
    /// from the scope. Scopes nest; inner facts join outer ones.
    pub fn with_assumed_facts<R>(
        &self,
        facts: &[(Expr, Facts)],
        body: impl FnOnce(&Ctx<'w>) -> R,
    ) -> R {
        let mut given: IdMap<Expr, Facts> = match &self.assumed {
            Some(outer) => outer.given.clone(),
            None => IdMap::default(),
        };
        for (e, extra) in facts {
            match given.get_mut(e) {
                Some(existing) => join(existing, extra),
                None => {
                    given.insert(*e, extra.clone());
                }
            }
        }
        let scope = Arc::new(AssumedScope {
            given,
            derived: Mutex::new(IdMap::default()),
        });
        let mut inner = self.nested(
            self.settings.clone(),
            self.recorder.clone(),
            self.invocation,
        );
        inner.assumed = Some(scope);
        body(&inner)
    }

    /// The expressions the facts in effect are about, in no order.
    #[doc(hidden)]
    pub fn assumed_expressions(&self) -> impl Iterator<Item = Expr> + '_ {
        self.assumed
            .iter()
            .flat_map(|scope| scope.given.keys().copied())
    }

    /// Runs `body` without the assumed facts about `dropped`. What binds a
    /// symbol uses it for the part the symbol is bound in: a fact about `x`
    /// outside is not about the `x` inside.
    #[doc(hidden)]
    pub fn without_assumed_facts<R>(
        &self,
        dropped: &IdSet<Expr>,
        body: impl FnOnce(&Ctx<'w>) -> R,
    ) -> R {
        let Some(scope) = &self.assumed else {
            return body(self);
        };
        let given: IdMap<Expr, Facts> = scope
            .given
            .iter()
            .filter(|(e, _)| !dropped.contains(*e))
            .map(|(e, facts)| (*e, facts.clone()))
            .collect();
        let mut inner = self.nested(
            self.settings.clone(),
            self.recorder.clone(),
            self.invocation,
        );
        inner.assumed = Some(Arc::new(AssumedScope {
            given,
            derived: Mutex::new(IdMap::default()),
        }));
        body(&inner)
    }

    /// The facts given to the innermost scope, in canonical order of their
    /// expressions; empty outside a scope. For recording only.
    pub(crate) fn assumed_given(&self) -> Vec<(Expr, Facts)> {
        let Some(scope) = &self.assumed else {
            return Vec::new();
        };
        let mut given: Vec<(Expr, Facts)> = scope
            .given
            .iter()
            .map(|(e, facts)| (*e, facts.clone()))
            .collect();
        given.sort_by(|a, b| self.compare(a.0, b.0));
        given
    }

    /// Runs `body` with no assumed facts: for everything that is stored.
    pub(crate) fn unassumed<R>(&self, body: impl FnOnce(&Ctx<'w>) -> R) -> R {
        if self.assumed.is_none() {
            return body(self);
        }
        let mut plain = self.nested(
            self.settings.clone(),
            self.recorder.clone(),
            self.invocation,
        );
        plain.assumed = None;
        body(&plain)
    }

    /// The facts of `e` that hold without any scoped assumptions.
    /// Use these when turning declared facts into a standalone theorem.
    #[inline]
    pub fn stored_facts(&self, e: Expr) -> Result<&'w Facts, Error> {
        Ok(&self.record_of(e)?.facts)
    }

    /// The facts of `e`: stored facts, joined with assumed facts in a
    /// [`with_assumed_facts`](Self::with_assumed_facts) scope.
    #[inline(always)]
    pub fn facts(&self, e: Expr) -> Result<Cow<'w, Facts>, Error> {
        let record = self.record_of(e)?;
        let Some(scope) = &self.assumed else {
            return Ok(Cow::Borrowed(&record.facts));
        };
        Ok(match self.assumed_facts(scope, e)? {
            Some(facts) => Cow::Owned(facts),
            None => Cow::Borrowed(&record.facts),
        })
    }

    /// `Some` when `e`'s facts depend on the scope. Memoized per scope, so
    /// each node is visited once.
    fn assumed_facts(&self, scope: &AssumedScope, e: Expr) -> Result<Option<Facts>, Error> {
        if let Some(known) = lock(&scope.derived).get(&e) {
            return Ok(known.clone());
        }
        let record = self.record_of(e)?;
        let mut derived = match &record.node {
            // What is assumed of a symbol says nothing about the one a call
            // binds under the same name.
            Node::Call { function, .. } if self.symbol_binding(*function).is_some() => None,
            Node::Call {
                function,
                arguments,
            } => {
                let mut affected = false;
                for &argument in arguments.iter() {
                    affected |= self.assumed_facts(scope, argument)?.is_some();
                }
                let rule = self
                    .registry()
                    .function_descriptor(*function)
                    .and_then(|descriptor| descriptor.facts);
                match rule {
                    Some(rule) if affected => {
                        let mut facts = rule(self, *function, arguments);
                        join(&mut facts, &record.facts);
                        Some(facts)
                    }
                    _ => None,
                }
            }
            Node::Guarded { value, .. } => self.assumed_facts(scope, *value)?.map(|mut facts| {
                join(&mut facts, &record.facts);
                facts
            }),
            _ => None,
        };
        if let Some(extra) = scope.given.get(&e) {
            let facts = derived.get_or_insert_with(|| record.facts.clone());
            join(facts, extra);
        }
        lock(&scope.derived).insert(e, derived.clone());
        Ok(derived)
    }
}

/// Both sets of facts hold, so their union does. The shape, the declared
/// domain, and slot values stay those of `into` (stored facts come first).
fn join(into: &mut Facts, extra: &Facts) {
    into.domain.standard.0 |= extra.domain.standard.0;
    into.bits.0 |= extra.bits.0;
    if into.domain.shape.is_none() {
        into.domain.shape = extra.domain.shape.clone();
    }
    if into.domain.custom.is_none() {
        into.domain.custom = extra.domain.custom;
    }
    for &(slot, value) in &extra.slots {
        if !into.slots.iter().any(|(existing, _)| *existing == slot) {
            into.slots.push((slot, value));
        }
    }
    into.slots.sort_by_key(|(slot, _)| slot.0);
}

/// The memo holds plain data, so a panic elsewhere cannot leave it
/// inconsistent; recover it rather than propagate the poison.
fn lock<T>(mutex: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    mutex
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

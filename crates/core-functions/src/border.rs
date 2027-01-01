//! The border where an operation reads expressions into another
//! representation (a polynomial, matrix entries, a number) and writes the
//! answer back.
//!
//! Construction keeps every condition it would lose. An operation that
//! computes elsewhere doesn't have that protection: a polynomial in the
//! generator `log(y)` no longer knows that `y = 0` is excluded, so a result
//! from which the generator cancelled would be defined too widely.
//!
//! [`keeping`] runs an operation so that this can't be forgotten. The
//! operation gets its arguments as an [`Input`], which holds the domain of
//! *all* of them from the start, read or not. It must return an [`Answer`],
//! and the only way to make one is to hand the `Input` back with the
//! result ([`Input::attach`]), which puts on the result every condition of
//! the arguments that the result doesn't show itself. Both types are
//! sealed: their fields are private and nothing else builds them.
//!
//! What the types can't exclude: [`Input::redescribe`] replaces the
//! recorded domain by an equal one that the caller vouches for (the
//! generators of a fraction plus the polynomials that must not vanish), and
//! [`Input::attach_showing`] believes that a result shows what it is said to
//! show. Each use gives its reason; searching for the names, and for
//! [`Input::bind`], lists everything that has to be believed here. An
//! operation registered without [`keeping`] is not covered, and neither is an
//! answer that can't carry a condition (an integer, a truth value): see
//! `docs/design/keeping-conditions.md`.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, FactBits, IdSet, NodeView, Value};

use crate::guards::{generator_guards_besides, has_domain_property, mentions};

/// The per-function property (`PropertyValue::Flag(true)`) of a head whose
/// call is defined exactly where all its arguments are, as an explicit
/// matrix. Only this module reads it, to compare entries instead of the
/// whole matrix; unlike
/// [`DEFINED_WITH_ARGUMENTS`](crate::DEFINED_WITH_ARGUMENTS) it doesn't
/// change the facts of a call.
pub const DEFINED_BY_ENTRIES: &str = "defined_by_entries";

/// The arguments of one call, and where they are defined.
#[must_use = "hand the input back with the result, or its conditions are lost"]
pub struct Input<'a> {
    arguments: &'a [Value],
    /// Which of the arguments are recorded already.
    opened: Vec<bool>,
    /// Values without their outer conditions; all of them must be defined.
    parts: Vec<Expr>,
    /// What must hold besides.
    conditions: Vec<Expr>,
    /// Symbols that the operation binds.
    bound: Vec<Expr>,
    /// Values that must be defined unless the condition beside them holds.
    unless: Vec<(Vec<Expr>, Expr)>,
}

/// A result that carries the conditions of the arguments it came from.
#[derive(Clone, Debug)]
#[must_use]
pub struct Answer(Value);

impl Answer {
    /// The result as the operation returns it, for its certificate.
    pub fn value(&self) -> &Value {
        &self.0
    }

    /// The expressions of the result: one, or the items of a list.
    pub fn expressions(&self) -> Vec<Expr> {
        let mut found = Vec::new();
        expressions(&self.0, &mut found);
        found
    }
}

/// Runs `operation` on `arguments`; its result keeps their conditions.
pub fn keeping(
    ctx: &Ctx<'_>,
    arguments: &[Value],
    operation: impl FnOnce(&Ctx<'_>, Input<'_>) -> Result<Answer, Error>,
) -> Result<Value, Error> {
    Ok(operation(ctx, Input::new(arguments))?.0)
}

/// The results of a method that splits cases, for [`keeping_cases`]. Only
/// [`Input::into_cases`] makes one, and every result added gets all the
/// conditions of the arguments besides those of its own case.
#[derive(Clone, Debug)]
#[must_use]
pub struct Cases {
    conditions: Vec<Expr>,
    values: Vec<Expr>,
}

impl Cases {
    /// Where the arguments are defined: what holds in every case, so that
    /// the method can leave out cases that contradict it.
    pub fn conditions(&self) -> &[Expr] {
        &self.conditions
    }

    /// Adds the result `value` of the case in which `case` holds. The
    /// conditions are all attached, also those that `value` shows: they are
    /// read off the result to tell the cases apart.
    pub fn add(&mut self, ctx: &Ctx<'_>, value: Expr, case: &[Expr]) -> Result<(), Error> {
        let mut conditions = case.to_vec();
        for &condition in &self.conditions {
            if !conditions.contains(&condition) {
                conditions.push(condition);
            }
        }
        self.values.push(if conditions.is_empty() {
            value
        } else {
            ctx.guarded(value, &conditions)?
        });
        Ok(())
    }

    /// How many results were added.
    pub fn count(&self) -> usize {
        self.values.len()
    }
}

/// As [`keeping`], for a method with one result per case. Each result
/// carries its conditions, in the order in which the cases were added.
pub fn keeping_cases(
    ctx: &Ctx<'_>,
    arguments: &[Value],
    operation: impl FnOnce(&Ctx<'_>, Input<'_>) -> Result<Cases, Error>,
) -> Result<Vec<Expr>, Error> {
    Ok(operation(ctx, Input::new(arguments))?.values)
}

impl<'a> Input<'a> {
    fn new(arguments: &'a [Value]) -> Self {
        Input {
            arguments,
            opened: vec![false; arguments.len()],
            parts: Vec::new(),
            conditions: Vec::new(),
            bound: Vec::new(),
            unless: Vec::new(),
        }
    }

    /// Starts a split into cases, with every condition of the arguments.
    pub fn into_cases(mut self, ctx: &Ctx<'_>) -> Result<Cases, Error> {
        Ok(Cases {
            conditions: self.conditions_beyond(ctx, &[])?,
            values: Vec::new(),
        })
    }

    /// The arguments as given, for certificates and for options that are no
    /// expressions.
    pub fn arguments(&self) -> &'a [Value] {
        self.arguments
    }

    /// The expression argument at `index`, computed if it was pending and
    /// without its outer conditions, which stay here. `None` when the
    /// argument is missing or no expression.
    pub fn open(&mut self, ctx: &Ctx<'_>, index: usize) -> Result<Option<Expr>, Error> {
        let Some(Value::Expr(e)) = self.arguments.get(index) else {
            return Ok(None);
        };
        let (value, conditions) = split(ctx, ctx.force(*e)?)?;
        if !std::mem::replace(&mut self.opened[index], true) {
            self.parts.push(value);
            self.conditions.extend_from_slice(&conditions);
        }
        Ok(Some(value))
    }

    /// The expressions in the list argument at `index`, each as by
    /// [`open`](Self::open). `None` when it is no list of expressions.
    pub fn open_list(&mut self, ctx: &Ctx<'_>, index: usize) -> Result<Option<Vec<Expr>>, Error> {
        let Some(Value::List(items)) = self.arguments.get(index) else {
            return Ok(None);
        };
        let mut values = Vec::with_capacity(items.len());
        let mut conditions = Vec::new();
        for item in items {
            let Value::Expr(e) = item else {
                return Ok(None);
            };
            let (value, more) = split(ctx, ctx.force(*e)?)?;
            values.push(value);
            conditions.extend_from_slice(&more);
        }
        if !std::mem::replace(&mut self.opened[index], true) {
            self.parts.extend_from_slice(&values);
            self.conditions.extend(conditions);
        }
        Ok(Some(values))
    }

    /// The conditions known so far: the outer ones of the arguments opened,
    /// and those required. Not the domains of the values themselves.
    pub fn outer_conditions(&self) -> &[Expr] {
        &self.conditions
    }

    /// Adds conditions the method itself needs, such as a nonzero pivot.
    pub fn require(&mut self, conditions: impl IntoIterator<Item = Expr>) {
        self.conditions.extend(conditions);
    }

    /// Replaces the values opened so far by `parts` and `conditions`: the
    /// caller vouches that the opened values are all defined exactly where
    /// every one of `parts` is and every one of `conditions` holds. The
    /// outer conditions and required ones stay. `reason` says why it is so.
    pub fn redescribe(
        &mut self,
        parts: &[Expr],
        conditions: impl IntoIterator<Item = Expr>,
        reason: &'static str,
    ) {
        debug_assert!(!reason.is_empty(), "say why the domain is the same");
        self.parts.clear();
        self.parts.extend_from_slice(parts);
        self.conditions.extend(conditions);
    }

    /// Names symbols that the operation binds, as the variable of a limit or
    /// the index of a sum. A condition that mentions one says nothing about
    /// the result and isn't attached: the method has to answer for it. The
    /// conditions on the other symbols hold or fail for all values of these.
    pub fn bind(&mut self, symbols: &[Expr]) {
        self.bound.extend_from_slice(symbols);
    }

    /// The argument at `index` is evaluated only where `unless` is false, as
    /// the terms of a sum over a range that may be empty: each of its
    /// conditions `c` becomes `unless ∨ c`. To be called instead of
    /// [`open`](Self::open).
    pub fn needed_unless(
        &mut self,
        ctx: &Ctx<'_>,
        index: usize,
        unless: Expr,
    ) -> Result<(), Error> {
        let Some(argument) = self.arguments.get(index) else {
            return Ok(());
        };
        if std::mem::replace(&mut self.opened[index], true) {
            return Ok(());
        }
        let mut values = Vec::new();
        expressions(argument, &mut values);
        for value in &mut values {
            *value = ctx.force_bounded(*value)?;
        }
        self.unless.push((values, unless));
        Ok(())
    }

    /// Every condition of the arguments that `shown` doesn't say itself;
    /// with nothing shown, all of them. For a method that must split cases
    /// or publish a partial answer before the result is known.
    pub fn conditions_beyond(&mut self, ctx: &Ctx<'_>, shown: &[Expr]) -> Result<Vec<Expr>, Error> {
        self.open_rest(ctx)?;
        let source = entries(ctx, &self.parts)?;
        let mut conditions = self.conditions.clone();
        if source.parts.is_empty()
            && source.conditions.is_empty()
            && conditions.is_empty()
            && self.unless.is_empty()
        {
            return Ok(conditions);
        }
        conditions.extend(source.conditions);
        let shown = entries(ctx, shown)?;
        if !source.parts.is_empty() {
            conditions.extend(generator_guards_besides(
                ctx,
                &source.parts,
                &shown.parts,
                &self.bound,
            )?);
        }
        conditions.retain(|condition| !shown.conditions.contains(condition));
        for (values, unless) in &self.unless {
            let needed = entries(ctx, values)?;
            let mut missing = needed.conditions;
            if !needed.parts.is_empty() {
                missing.extend(generator_guards_besides(
                    ctx,
                    &needed.parts,
                    &shown.parts,
                    &self.bound,
                )?);
            }
            for condition in missing {
                // Before the disjunction: `unless` may be about the range.
                if !shown.conditions.contains(&condition) && !mentions(ctx, condition, &self.bound)?
                {
                    conditions
                        .push(ctx.construct_builtin(BuiltinFunction::Or, &[*unless, condition])?);
                }
            }
        }
        let mut kept = Vec::with_capacity(conditions.len());
        for condition in conditions {
            if !mentions(ctx, condition, &self.bound)? {
                kept.push(condition);
            }
        }
        Ok(kept)
    }

    /// The result `value`, defined only where all arguments are and the
    /// required conditions hold.
    pub fn attach(mut self, ctx: &Ctx<'_>, value: Expr) -> Result<Answer, Error> {
        let value = self.with_conditions(ctx, value, &[value])?;
        Ok(Answer(Value::Expr(value)))
    }

    /// As [`attach`](Self::attach), for a result whose head isn't read: the
    /// caller vouches that `value` is undefined wherever one of `shown` is.
    /// An unevaluated limit shows its expression so. `reason` says why.
    pub fn attach_showing(
        mut self,
        ctx: &Ctx<'_>,
        value: Expr,
        shown: &[Expr],
        reason: &'static str,
    ) -> Result<Answer, Error> {
        debug_assert!(!reason.is_empty(), "say why the result shows this");
        let value = self.with_conditions(ctx, value, shown)?;
        Ok(Answer(Value::Expr(value)))
    }

    /// A list of results. Each item gets the conditions, because it can be
    /// taken out of the list alone.
    pub fn attach_all(mut self, ctx: &Ctx<'_>, values: &[Expr]) -> Result<Answer, Error> {
        let mut items = Vec::with_capacity(values.len());
        for &value in values {
            items.push(Value::Expr(self.with_conditions(ctx, value, &[value])?));
        }
        Ok(Answer(Value::List(items)))
    }

    fn with_conditions(
        &mut self,
        ctx: &Ctx<'_>,
        value: Expr,
        shown: &[Expr],
    ) -> Result<Expr, Error> {
        let conditions = self.conditions_beyond(ctx, shown)?;
        if conditions.is_empty() {
            return Ok(value);
        }
        ctx.guarded(value, &conditions)
    }

    /// Records the arguments the operation never opened: a result that
    /// ignores an argument is still undefined where the argument is.
    fn open_rest(&mut self, ctx: &Ctx<'_>) -> Result<(), Error> {
        for index in 0..self.arguments.len() {
            if std::mem::replace(&mut self.opened[index], true) {
                continue;
            }
            let mut found = Vec::new();
            expressions(&self.arguments[index], &mut found);
            for e in found {
                let (value, conditions) = split(ctx, ctx.force_bounded(e)?)?;
                self.parts.push(value);
                self.conditions.extend_from_slice(&conditions);
            }
        }
        Ok(())
    }
}

fn split(ctx: &Ctx<'_>, e: Expr) -> Result<(Expr, Vec<Expr>), Error> {
    Ok(match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
        _ => (e, Vec::new()),
    })
}

/// The expressions of `value`, also those inside nested lists.
fn expressions(value: &Value, found: &mut Vec<Expr>) {
    match value {
        Value::Expr(e) => found.push(*e),
        Value::List(items) => {
            for item in items {
                expressions(item, found);
            }
        }
        _ => {}
    }
}

/// What a list of values asks for, with explicit matrices taken apart.
#[derive(Default)]
struct Entries {
    /// Values that must be defined, without those defined everywhere.
    parts: Vec<Expr>,
    /// Conditions of guarded values; these must hold, not only be defined.
    conditions: Vec<Expr>,
}

/// `values` with every explicit matrix and tuple replaced by its entries.
fn entries(ctx: &Ctx<'_>, values: &[Expr]) -> Result<Entries, Error> {
    let mut pending: Vec<Expr> = values.iter().rev().copied().collect();
    let mut seen = IdSet::default();
    let mut found = Entries::default();
    let mut key = None;
    while let Some(e) = pending.pop() {
        if !ctx
            .stored_facts(e)?
            .bits
            .contains(FactBits::HAS_PARTIAL | FactBits::HAS_PENDING)
            || !seen.insert(e)
        {
            continue;
        }
        ctx.check()?;
        match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Tuple.id()
                || has_domain_property(ctx, function, DEFINED_BY_ENTRIES, &mut key) =>
            {
                pending.extend(arguments.iter().rev());
            }
            NodeView::Guarded { value, conditions } => {
                found.conditions.extend_from_slice(conditions);
                pending.push(value);
            }
            // A constant such as `∞` or `ℕ`, which a range or a limit names:
            // arithmetic with it may be undefined, but it is not. A user's
            // function without arguments is no `Call`.
            NodeView::Call { arguments: [], .. } => {}
            _ => found.parts.push(e),
        }
    }
    Ok(found)
}

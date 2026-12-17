use crate::node::Node;
use crate::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, Facts};

impl<'w> Ctx<'w> {
    /// Attaches conditions to a value (the mechanism behind `.assume` and
    /// construction guards). Conditions already proved by facts are dropped
    /// by the rules that produce them, not here.
    ///
    /// The result is never a guarded value inside a guarded value: guards
    /// on `value` and on the conditions themselves merge into one set,
    /// sorted canonically and deduplicated. The constant `True` is dropped;
    /// the constant `False` raises `Undefined`.
    pub fn guarded(&self, value: Expr, conditions: &[Expr]) -> Result<Expr, Error> {
        let mut all = Vec::new();
        let base = self.strip_guard(value, &mut all)?;
        if conditions.is_empty() && all.is_empty() {
            return Ok(base);
        }
        all.reserve(conditions.len());
        for &condition in conditions {
            let condition = self.strip_guard(condition, &mut all)?;
            all.push(condition);
        }
        let mut kept = 0;
        for index in 0..all.len() {
            let condition = all[index];
            match self.constant_truth(condition)? {
                Some(true) => {}
                Some(false) => {
                    return Err(Error::new(
                        ErrorKind::Undefined {
                            condition: Some(condition),
                        },
                        "the value is undefined: a condition it needs is false",
                    ));
                }
                None => {
                    all[kept] = condition;
                    kept += 1;
                }
            }
        }
        all.truncate(kept);
        all.sort_by(|a, b| self.compare(*a, *b));
        all.dedup();
        if all.is_empty() {
            return Ok(base);
        }
        // Look the guarded value up before building its node.
        let hash = self.guarded_hash(base, &all)?;
        if let Some(index) = self.store().find_guarded(base, &all, hash) {
            return Ok(self.workspace.handle(index));
        }
        let node = Node::Guarded {
            value: base,
            conditions: all.into_boxed_slice(),
        };
        self.intern_new(node, hash, false, |ctx, node| {
            let Node::Guarded { value, conditions } = node else {
                unreachable!()
            };
            let mut facts: Facts = ctx.record_of(*value)?.facts.clone();
            facts.bits.0 |= ctx.contained_bits(conditions.iter().copied())?;
            Ok(facts)
        })
    }

    /// Returns the value inside a guard (or `e` itself), adding the guard's
    /// conditions to `guards`. Also checks the handle.
    pub(crate) fn strip_guard(&self, e: Expr, guards: &mut Vec<Expr>) -> Result<Expr, Error> {
        match &self.record_of(e)?.node {
            Node::Guarded { value, conditions } => {
                guards.extend(conditions.iter().copied());
                Ok(*value)
            }
            _ => Ok(e),
        }
    }

    pub(crate) fn strip_guards(
        &self,
        arguments: &[Expr],
        guards: &mut Vec<Expr>,
    ) -> Result<Vec<Expr>, Error> {
        arguments
            .iter()
            .map(|&e| self.strip_guard(e, guards))
            .collect()
    }

    /// `Some` for the nullary built-ins `True` and `False`.
    fn constant_truth(&self, e: Expr) -> Result<Option<bool>, Error> {
        Ok(match &self.record_of(e)?.node {
            Node::Call {
                function,
                arguments,
            } if arguments.is_empty() => {
                if *function == BuiltinFunction::True.id() {
                    Some(true)
                } else if *function == BuiltinFunction::False.id() {
                    Some(false)
                } else {
                    None
                }
            }
            _ => None,
        })
    }
}

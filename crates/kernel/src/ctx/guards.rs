use crate::handles::Handles;
use crate::node::Node;
use crate::workspace::guard_memo::GuardMemo;
use crate::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, FactBits, Facts, GuardRewriteHead, NodeView,
    Rational,
};

impl<'w> Ctx<'w> {
    #[cold]
    #[inline(never)]
    pub(crate) fn rewrite_guarded_call(
        &self,
        head: GuardRewriteHead,
        args: &[Expr],
        guards: &[Expr],
    ) -> Result<Option<Expr>, Error> {
        if self.assumed.is_some() || args.len() < 2 {
            return Ok(None);
        }
        let Some(rewrite) = self.registry().guard_rewrite else {
            return Ok(None);
        };
        let mut sorted = Handles::with_capacity(guards.len());
        sorted.extend_from_slice(guards);
        sorted.as_mut_slice().sort_unstable_by_key(|e| e.index());
        let mut unique = 0;
        for i in 0..sorted.len() {
            let guard = sorted.as_slice()[i];
            if unique == 0 || sorted.as_slice()[unique - 1] != guard {
                sorted.as_mut_slice()[unique] = guard;
                unique += 1;
            }
        }
        sorted.truncate(unique);
        rewrite(self, head, args, sorted.as_slice())
    }

    /// A cheap sibling rebuild already performed under these conditions.
    /// Recording replays the rebuild, so construction steps are not lost.
    #[doc(hidden)]
    pub fn guard_rewrite_cached(&self, guards: &[Expr], value: Expr) -> Option<Expr> {
        if self.recording() {
            return None;
        }
        self.workspace.guard_memo.get()?.get(guards, value)
    }

    /// Remembers a rewrite in the current workspace and generation only.
    #[doc(hidden)]
    pub fn remember_guard_rewrite(&self, guards: &[Expr], value: Expr, result: Expr) {
        if !self.recording() {
            self.workspace
                .guard_memo
                .get_or_init(|| GuardMemo::new(self.workspace.engine_memory().clone()))
                .set(guards, value, result);
        }
    }

    /// Attaches conditions to a value (the mechanism behind `.assume` and
    /// construction guards). Conditions already proved by facts are dropped
    /// by the rules that produce them, not here.
    ///
    /// The result is never a guarded value inside a guarded value: guards
    /// on `value` and on the conditions themselves merge into one set,
    /// sorted canonically and deduplicated. True constant conditions,
    /// including exact numeric comparisons, are dropped; false ones raise
    /// `Undefined`.
    pub fn guarded(&self, value: Expr, conditions: &[Expr]) -> Result<Expr, Error> {
        Ok(self.guarded_marked(value, conditions)?.0)
    }

    /// [`guarded`](Self::guarded), and whether the result is a guarded
    /// node (no condition remained: the bare value).
    pub(crate) fn guarded_marked(
        &self,
        value: Expr,
        conditions: &[Expr],
    ) -> Result<(Expr, bool), Error> {
        let mut all = Handles::with_capacity(conditions.len());
        let base = self.strip_guard(value, &mut all)?;
        if conditions.is_empty() && all.is_empty() {
            return Ok((base, false));
        }
        for &condition in conditions {
            let condition = self.strip_guard(condition, &mut all)?;
            all.push(condition);
        }
        let mut kept = 0;
        for index in 0..all.len() {
            let condition = all.as_slice()[index];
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
                    all.as_mut_slice()[kept] = condition;
                    kept += 1;
                }
            }
        }
        all.truncate(kept);
        let sorted = all.as_mut_slice();
        sorted.sort_by(|a, b| self.compare(*a, *b));
        // Deduplicate: equal conditions are adjacent once sorted.
        let mut unique = 0;
        for index in 0..sorted.len() {
            if unique == 0 || sorted[index] != sorted[unique - 1] {
                sorted[unique] = sorted[index];
                unique += 1;
            }
        }
        all.truncate(unique);
        if all.is_empty() {
            return Ok((base, false));
        }
        // Look the guarded value up before building its node.
        let hash = self.guarded_hash(base, all.as_slice())?;
        if let Some(index) = self.store().find_guarded(base, all.as_slice(), hash) {
            return Ok((self.workspace.handle(index), true));
        }
        let node = Node::Guarded {
            value: base,
            conditions: all.into_boxed_slice(),
        };
        let e = self.intern_new(node, hash, false, |ctx, node| {
            let Node::Guarded { value, conditions } = node else {
                unreachable!()
            };
            let mut facts: Facts = ctx.record_of(*value)?.facts.clone();
            facts.bits.0 |= FactBits::HAS_PARTIAL;
            facts.bits.0 |= ctx.contained_bits(conditions.iter().copied())?;
            Ok(facts)
        })?;
        Ok((e, true))
    }

    /// Returns the value inside a guard (or `e` itself), adding the guard's
    /// conditions to `guards`. Also checks the handle.
    pub(crate) fn strip_guard(&self, e: Expr, guards: &mut Handles) -> Result<Expr, Error> {
        match &self.record_of(e)?.node {
            Node::Guarded { value, conditions } => {
                guards.extend_from_slice(conditions);
                Ok(*value)
            }
            _ => Ok(e),
        }
    }

    pub(crate) fn strip_guards(
        &self,
        arguments: &[Expr],
        guards: &mut Handles,
    ) -> Result<Vec<Expr>, Error> {
        arguments
            .iter()
            .map(|&e| self.strip_guard(e, guards))
            .collect()
    }

    /// Decide only literal truth values and comparisons of exact numbers.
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
            Node::Call {
                function,
                arguments,
            } if arguments.len() == 2 => {
                use BuiltinFunction as B;
                let f = *function;
                if ![
                    B::Equal,
                    B::NotEqual,
                    B::Less,
                    B::LessOrEqual,
                    B::Greater,
                    B::GreaterOrEqual,
                ]
                .iter()
                .any(|b| b.id() == f)
                {
                    return Ok(None);
                }
                let literal = |e| {
                    Ok::<_, Error>(match self.view(e)? {
                        NodeView::Integer(n) => Some(Rational::from_integer(n.clone())),
                        NodeView::Rational(q) => Some(q.clone()),
                        _ => None,
                    })
                };
                let (Some(a), Some(b)) = (literal(arguments[0])?, literal(arguments[1])?) else {
                    return Ok(None);
                };
                let order = a.cmp(&b);
                match f {
                    f if f == B::Equal.id() => Some(order.is_eq()),
                    f if f == B::NotEqual.id() => Some(!order.is_eq()),
                    f if f == B::Less.id() => Some(order.is_lt()),
                    f if f == B::LessOrEqual.id() => Some(!order.is_gt()),
                    f if f == B::Greater.id() => Some(order.is_gt()),
                    _ => Some(!order.is_lt()),
                }
            }
            _ => None,
        })
    }
}

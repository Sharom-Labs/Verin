use std::borrow::Cow;
use std::sync::Arc;

use super::hashing::internal;
use crate::node::Node;
use crate::store::PendingCall;
use crate::{
    Ctx, Error, ErrorKind, Expr, FactBits, Facts, IdMap, NodeView, OperationId, PendingSpec, Value,
};

impl<'w> Ctx<'w> {
    /// Defers a declared operation, using any cheap validation and facts
    /// the operation registered, and captures the current result settings.
    pub fn defer_operation(
        &self,
        operation: OperationId,
        arguments: Vec<Value>,
    ) -> Result<Expr, Error> {
        self.defer_arguments(operation, Cow::Owned(arguments))
    }

    /// Like [`Self::defer_operation`], borrowing the arguments until a new
    /// pending value needs to own them.
    #[doc(hidden)]
    pub fn defer_borrowed(
        &self,
        operation: OperationId,
        arguments: &[Value],
    ) -> Result<Expr, Error> {
        self.defer_arguments(operation, Cow::Borrowed(arguments))
    }

    fn defer_arguments(
        &self,
        operation: OperationId,
        arguments: Cow<'_, [Value]>,
    ) -> Result<Expr, Error> {
        self.check()?;
        let entry = self
            .registry()
            .operation_entry(operation)
            .ok_or_else(|| internal("unknown operation"))?;
        let facts = match entry.pending_facts {
            Some(hook) => self.unassumed(|ctx| {
                hook(
                    ctx,
                    ctx.registry().operation_name(operation),
                    arguments.as_ref(),
                )
            })?,
            None => Default::default(),
        };
        let call = PendingCall {
            operation,
            arguments,
            settings: &self.settings,
            stop: None,
        };
        self.intern_pending(call, facts)
    }

    /// The origin operation of a pending node, without evaluating it.
    pub fn pending_operation(&self, expression: Expr) -> Result<Option<OperationId>, Error> {
        let NodeView::Pending(id) = self.view(expression)? else {
            return Ok(None);
        };
        let entry = self
            .store()
            .pending(id)
            .ok_or_else(|| internal("unknown pending value"))?;
        Ok(Some(entry.spec.operation))
    }

    /// Whether this computation still has work left. Never starts it.
    pub fn is_deferred(&self, expression: Expr) -> Result<bool, Error> {
        if !self.workspace().has_pending(expression)? {
            return Ok(false);
        }
        let mut stack = vec![expression];
        let mut seen = crate::IdSet::default();
        while let Some(e) = stack.pop() {
            if !self.workspace().has_pending(e)? || !seen.insert(e) {
                continue;
            }
            self.check()?;
            match self.view(e)? {
                NodeView::Pending(id) => {
                    let entry = self
                        .store()
                        .pending(id)
                        .ok_or_else(|| internal("unknown pending value"))?;
                    let Some(result) = entry.result.get() else {
                        return Ok(true);
                    };
                    stack.push(*result);
                }
                NodeView::Call { arguments, .. } => stack.extend_from_slice(arguments),
                NodeView::Apply { head, arguments } => {
                    stack.push(head);
                    stack.extend_from_slice(arguments);
                }
                NodeView::Guarded { value, conditions } => {
                    stack.push(value);
                    stack.extend_from_slice(conditions);
                }
                NodeView::Lambda { body, .. } => stack.push(body),
                _ => {}
            }
        }
        Ok(false)
    }

    /// Creates a deferred value. Its facts are available at once.
    ///
    /// Pending values are identified by their specification (operation,
    /// arguments, and the captured settings that can change a result): the same specification twice gives
    /// the same value, which is computed at most once.
    pub fn pending(&self, spec: PendingSpec) -> Result<Expr, Error> {
        self.make_pending(spec, None)
    }

    /// Creates an unbounded computation. Ordinary force must decline; the
    /// producing area answers bounded queries using its captured spec.
    pub fn unbounded_pending(&self, spec: PendingSpec, stop: &'static str) -> Result<Expr, Error> {
        self.make_pending(spec, Some(stop))
    }

    fn make_pending(&self, spec: PendingSpec, stop: Option<&'static str>) -> Result<Expr, Error> {
        let call = PendingCall {
            operation: spec.operation,
            arguments: Cow::Owned(spec.arguments),
            settings: &spec.settings,
            stop,
        };
        self.intern_pending(call, spec.facts)
    }

    fn intern_pending(&self, call: PendingCall<'_>, facts: Facts) -> Result<Expr, Error> {
        let key = self.pending_key(call.operation, &call.arguments, call.settings, call.stop)?;
        // Interning a pending node runs no user code, so it may happen under
        // the pending-table lock.
        self.store()
            .pending_value(key, call, facts, |id, mut facts| {
                facts.bits.0 |= FactBits::HAS_PENDING;
                self.intern(Node::Pending(id), false, |_, _| Ok(facts))
            })
    }

    /// Reads initialized unbounded state without creating a pending value.
    /// The producer still owns the state and its synchronization.
    #[doc(hidden)]
    pub fn existing_unbounded_state<T: Default + Send + Sync + 'static>(
        &self,
        operation: OperationId,
        arguments: &[Value],
        settings: &Arc<crate::Settings>,
        stop: &'static str,
    ) -> Result<Option<&T>, Error> {
        let key = self.pending_key(operation, arguments, settings, Some(stop))?;
        let call = PendingCall {
            operation,
            arguments: Cow::Borrowed(arguments),
            settings,
            stop: Some(stop),
        };
        let Some(expression) = self.store().existing_pending(key, &call) else {
            return Ok(None);
        };
        let NodeView::Pending(id) = self.view(expression)? else {
            return Err(internal("pending index contains a settled node"));
        };
        self.store()
            .pending(id)
            .and_then(|entry| entry.unbounded.as_ref())
            .and_then(|pending| pending.state.get())
            .map(|state| {
                state
                    .downcast_ref::<T>()
                    .ok_or_else(|| internal("wrong type of pending memo"))
            })
            .transpose()
    }

    /// Inspects an unbounded computation produced by `operation`, without
    /// forcing it. `body` uses its captured settings, not the caller's local
    /// assumptions, so memoized answers can be shared across callers.
    pub fn with_unbounded<T: Default + Send + Sync + 'static, R>(
        &self,
        expression: Expr,
        operation: crate::OperationId,
        body: impl FnOnce(&Ctx<'w>, &PendingSpec, &T) -> Result<R, Error>,
    ) -> Result<Option<R>, Error> {
        let NodeView::Pending(id) = self.view(expression)? else {
            return Ok(None);
        };
        let entry = self
            .store()
            .pending(id)
            .ok_or_else(|| internal("unknown pending value"))?;
        let Some(unbounded) = &entry.unbounded else {
            return Ok(None);
        };
        if entry.spec.operation != operation {
            return Ok(None);
        }
        let state = unbounded.state.get_or_init(|| Box::new(T::default()));
        let state = state
            .downcast_ref::<T>()
            .ok_or_else(|| internal("wrong type of pending memo"))?;
        // Result settings are captured. Requesting a certificate on this
        // observation is not a result setting, and must still record.
        let mut settings = entry.spec.settings.clone();
        if settings.recording != self.settings.recording
            || settings.minimum_evidence != self.settings.minimum_evidence
        {
            let settings = std::sync::Arc::make_mut(&mut settings);
            settings.recording = self.settings.recording;
            settings.minimum_evidence = self.settings.minimum_evidence;
        }
        self.unassumed(|plain| plain.with_settings(settings, |ctx| body(ctx, &entry.spec, state)))
            .map(Some)
    }

    /// Computes a pending value (with the settings it captured) and returns
    /// the result; a presentation view exposes its underlying value. Other
    /// values are returned unchanged. The result is kept,
    /// so forcing again does not recompute.
    pub fn force(&self, e: Expr) -> Result<Expr, Error> {
        self.force_until(e, false, false, false)
    }

    /// Observes bounded work while leaving an unbounded computation available
    /// to an operation with a finite structural query.
    pub fn force_bounded(&self, e: Expr) -> Result<Expr, Error> {
        self.force_until(e, true, false, false)
    }

    /// Observes the steps of a pending invocation with the current recorder.
    /// An ordinary memo holds only the result, not a trace, so observe the
    /// root invocation again if needed. Result settings still come from it.
    #[doc(hidden)]
    pub fn force_recorded(&self, e: Expr) -> Result<Expr, Error> {
        self.force_until(e, false, false, self.recording())
    }

    fn force_until(
        &self,
        e: Expr,
        bounded_only: bool,
        keep_presentation: bool,
        replay_root: bool,
    ) -> Result<Expr, Error> {
        let mut current = e;
        loop {
            let record = self.record_of(current)?;
            let view = record.node.view();
            if !keep_presentation
                && record.facts.bits.contains(FactBits::PRESENTATION)
                && let NodeView::Call {
                    arguments: [value, ..],
                    ..
                } = view
            {
                current = *value;
                continue;
            }
            let NodeView::Pending(id) = view else {
                return Ok(current);
            };
            let entry = self
                .store()
                .pending(id)
                .ok_or_else(|| internal("unknown pending value"))?;
            if let Some(unbounded) = &entry.unbounded {
                if bounded_only {
                    return Ok(current);
                }
                let name = self.registry().operation_name(entry.spec.operation);
                return Err(Error::new(
                    ErrorKind::InvalidArgument {
                        parameter: unbounded.stop.to_owned(),
                    },
                    format!(
                        "{name} is unbounded; give {}= a finite stop",
                        unbounded.stop
                    ),
                ));
            }
            if !(replay_root && current == e)
                && let Some(result) = entry.result.get()
            {
                current = *result;
                continue;
            }
            let spec = &entry.spec;
            // The result is kept for everyone, so it is computed without any
            // facts assumed by an enclosing `.assume`.
            let settings = if self.recording() && !spec.settings.recording {
                std::sync::Arc::new(crate::Settings {
                    recording: true,
                    ..spec.settings.as_ref().clone()
                })
            } else {
                spec.settings.clone()
            };
            let output = self
                .unassumed(|plain| {
                    plain.with_settings(settings, |ctx| {
                        ctx.call_observing(spec.operation, spec.arguments.clone())
                    })
                })
                .map_err(|mut error| {
                    if let ErrorKind::Interrupted {
                        resume: resume @ None,
                        ..
                    } = &mut error.kind
                    {
                        *resume = Some(id);
                    }
                    let name = self.registry().operation_name(spec.operation);
                    error
                        .message
                        .push_str(&format!(" (while evaluating deferred `{name}`)"));
                    error
                })?;
            let Value::Expr(result) = output else {
                return Err(internal(
                    "a deferred operation returned something other than an expression",
                ));
            };
            self.check_handle(result)?;
            // Kept as its own result, it would be looked up forever.
            if result == current {
                return Err(internal("a deferred operation returned itself"));
            }
            // A smaller form is valid but not final. Do not memoize it as
            // the answer to a later observation with a larger scope budget.
            if let Some(best) = self.incomplete_best_info(result)? {
                return Ok(if keep_presentation {
                    result
                } else {
                    best.value
                });
            }
            // Another thread may have finished first; both results are equal
            // by determinism, and the first one stored is kept.
            let _ = entry.result.set(result);
            current = *entry.result.get().unwrap_or(&result);
        }
    }

    /// Observes an expression, computing pending values anywhere inside it.
    pub fn force_tree(&self, e: Expr) -> Result<Expr, Error> {
        if self.facts(e)?.bits.0 & FactBits::HAS_PENDING == 0 {
            return Ok(e);
        }
        self.force_parts(e, &mut IdMap::default())
    }

    fn force_parts(&self, e: Expr, memo: &mut IdMap<Expr, Expr>) -> Result<Expr, Error> {
        if self.facts(e)?.bits.0 & FactBits::HAS_PENDING == 0 {
            return Ok(e);
        }
        if let Some(&done) = memo.get(&e) {
            return Ok(done);
        }
        self.check()?;
        let result = match self.view(e)? {
            NodeView::Pending(_) => {
                let result = self.force_until(e, false, true, false)?;
                self.force_parts(result, memo)?
            }
            NodeView::Call {
                function,
                arguments,
            } => self.construct(function, &self.force_all(arguments, memo)?)?,
            NodeView::Apply { head, arguments } => {
                let head = self.force_parts(head, memo)?;
                self.apply(head, &self.force_all(arguments, memo)?)?
            }
            NodeView::Guarded { value, conditions } => {
                let value = self.force_parts(value, memo)?;
                self.guarded(value, &self.force_all(conditions, memo)?)?
            }
            NodeView::Lambda { arity, body } => {
                self.lambda(arity, self.force_parts(body, memo)?)?
            }
            _ => e,
        };
        memo.insert(e, result);
        Ok(result)
    }

    fn force_all(&self, items: &[Expr], memo: &mut IdMap<Expr, Expr>) -> Result<Vec<Expr>, Error> {
        items
            .iter()
            .map(|&item| self.force_parts(item, memo))
            .collect()
    }
}

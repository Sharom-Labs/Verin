use super::hashing::internal;
use crate::node::Node;
use crate::{Ctx, Error, ErrorKind, Expr, FactBits, NodeView, PendingSpec, Value};

impl<'w> Ctx<'w> {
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
        fn contains_callback(value: &Value) -> bool {
            match value {
                Value::CostFunction(_) => true,
                Value::List(items) => items.iter().any(contains_callback),
                _ => false,
            }
        }
        if spec.arguments.iter().any(contains_callback) {
            return Err(Error::new(
                ErrorKind::InvalidArgument {
                    parameter: "cost".to_owned(),
                },
                "a callable cost needs an eager simplification",
            ));
        }
        let key = self.pending_key(&spec, stop)?;
        let mut facts = spec.facts.clone();
        facts.bits.0 |= FactBits::HAS_PENDING;
        // Interning a pending node runs no user code, so it may happen under
        // the pending-table lock.
        self.store().pending_value(key, spec, stop, |id| {
            self.intern(Node::Pending(id), false, |_, _| Ok(facts))
        })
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
        let mut current = e;
        loop {
            let record = self.record_of(current)?;
            let view = record.node.view();
            if record.facts.bits.contains(FactBits::PRESENTATION)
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
            if let Some(result) = entry.result.get() {
                current = *result;
                continue;
            }
            let spec = &entry.spec;
            // The result is kept for everyone, so it is computed without any
            // facts assumed by an enclosing `.assume`.
            let output = self
                .unassumed(|plain| {
                    plain.with_settings(spec.settings.clone(), |ctx| {
                        ctx.call(spec.operation, &spec.arguments)
                    })
                })
                .map_err(|mut error| {
                    if let ErrorKind::LimitReached {
                        resume: resume @ None,
                        ..
                    } = &mut error.kind
                    {
                        *resume = Some(id);
                    }
                    error
                })?;
            let Value::Expr(result) = output else {
                return Err(internal(
                    "a deferred operation returned something other than an expression",
                ));
            };
            self.check_handle(result)?;
            // Another thread may have finished first; both results are equal
            // by determinism, and the first one stored is kept.
            let _ = entry.result.set(result);
            current = *entry.result.get().unwrap_or(&result);
        }
    }
}

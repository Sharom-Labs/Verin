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
        let key = self.pending_key(&spec)?;
        let mut facts = spec.facts.clone();
        facts.bits.0 |= FactBits::HAS_PENDING;
        // Interning a pending node runs no user code, so it may happen under
        // the pending-table lock.
        self.store().pending_value(key, spec, |id| {
            self.intern(Node::Pending(id), false, |_, _| Ok(facts))
        })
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
            if let Some(result) = entry.result.get() {
                current = *result;
                continue;
            }
            let spec = &entry.spec;
            // The result is kept for everyone, so it is computed without any
            // facts assumed by an enclosing `.assume`.
            let output = self
                .unassumed(|plain| {
                    // Recording belongs to the observer, not the interned
                    // computation (which may have been created unrecorded).
                    let mut settings = spec.settings.clone();
                    if plain.recording() && !settings.recording {
                        std::sync::Arc::make_mut(&mut settings).recording = true;
                    }
                    plain.with_settings(settings, |ctx| ctx.call(spec.operation, &spec.arguments))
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

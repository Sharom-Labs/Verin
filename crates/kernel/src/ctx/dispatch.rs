use super::digest::Invocation;
use super::hashing::internal;
use crate::registry::OperationEntry;
use crate::{Ctx, Error, ErrorKind, OperationId, ResultCache, Step, Value};

impl<'w> Ctx<'w> {
    /// Observes lazy operands before dispatch, except where the operation
    /// answers a structural query directly. Raw engine dispatch remains
    /// available to algorithms that manage their own observation.
    pub fn call_observing(
        &self,
        operation: OperationId,
        arguments: Vec<Value>,
    ) -> Result<Value, Error> {
        self.record_success(|ctx| ctx.observe_and_call(operation, arguments))
    }

    fn observe_and_call(
        &self,
        operation: OperationId,
        arguments: Vec<Value>,
    ) -> Result<Value, Error> {
        let entry = self
            .registry()
            .operation_entry(operation)
            .ok_or_else(|| internal("unknown operation"))?;
        let mut arguments = arguments;
        for argument in arguments
            .iter_mut()
            .skip(usize::from(entry.structural_prefix))
        {
            self.observe_argument(argument)?;
        }
        self.call_impl(operation, &arguments)
    }

    fn observe_argument(&self, argument: &mut Value) -> Result<(), Error> {
        match argument {
            Value::Expr(e) => *e = self.force_tree(*e)?,
            Value::List(items) => {
                for item in items {
                    self.observe_argument(item)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// Calls an operation through the dispatch table. This is how areas call
    /// each other without compiling against each other.
    ///
    /// The implementation runs with this call as the
    /// invocation, so fresh symbols it makes depend only on the operation and
    /// its arguments. A step is recorded if recording is on. Operations
    /// registered as cacheable go through the workspace's result cache, if
    /// one is attached.
    pub fn call(&self, operation: OperationId, arguments: &[Value]) -> Result<Value, Error> {
        self.record_success(|ctx| ctx.call_impl(operation, arguments))
    }

    fn record_success(
        &self,
        body: impl FnOnce(&Self) -> Result<Value, Error>,
    ) -> Result<Value, Error> {
        let Some(staged) = self
            .active_recorder()
            .and_then(|recorder| recorder.stage_operation())
        else {
            return body(self);
        };
        let mut scope = self.nested(
            self.settings.clone(),
            Some(staged.recorder.clone()),
            self.invocation,
        );
        scope.checkpoints.clone_from(&self.checkpoints);
        let value = body(&scope)?;
        staged.commit();
        Ok(value)
    }

    fn call_impl(&self, operation: OperationId, arguments: &[Value]) -> Result<Value, Error> {
        self.check()?;
        let entry = self
            .registry()
            .operation_entry(operation)
            .ok_or_else(|| internal("unknown operation"))?;
        if entry.cacheable
            && let Some(cache) = self.workspace.result_cache()
            && entry.cache_when.is_none_or(|when| when(self, arguments))
        {
            return self.call_through_cache(cache.as_ref(), entry, operation, arguments);
        }
        self.check_values(arguments)?;
        let invocation = Invocation::new(operation, arguments);
        let inner = self.nested(
            self.settings.clone(),
            self.recorder.clone(),
            Some(&invocation),
        );
        let output = (entry.implementation)(&inner, arguments)?;
        self.record(|| Step {
            operation,
            inputs: arguments.to_vec(),
            output: output.clone(),
            rule: None,
            certificate: None,
        });
        Ok(output)
    }

    /// Calls a cacheable operation through the workspace's result cache.
    /// Kept out of line so other calls pay only the flag test.
    #[cold]
    #[inline(never)]
    fn call_through_cache(
        &self,
        cache: &dyn ResultCache,
        entry: &OperationEntry,
        operation: OperationId,
        arguments: &[Value],
    ) -> Result<Value, Error> {
        // Results inside `.assume` depend on the assumed facts, which no key
        // covers: those calls are never cached.
        if self.assumed.is_some() {
            return self.run_operation(entry, operation, arguments, false);
        }
        let scope;
        let outer = if self.checkpoints.is_some() {
            scope = self.nested(
                self.settings.clone(),
                self.recorder.clone(),
                self.invocation,
            );
            &scope
        } else {
            self
        };
        cache.call(outer, operation, arguments, &mut |ctx| {
            ctx.run_operation(entry, operation, arguments, true)
        })
    }

    /// The uncached body of [`call`](Self::call), for the cache to run.
    fn run_operation(
        &self,
        entry: &OperationEntry,
        operation: OperationId,
        arguments: &[Value],
        use_checkpoints: bool,
    ) -> Result<Value, Error> {
        self.check_values(arguments)?;
        let invocation = Invocation::new(operation, arguments);
        let mut inner = self.nested(
            self.settings.clone(),
            self.recorder.clone(),
            Some(&invocation),
        );
        if use_checkpoints {
            inner.checkpoints.clone_from(&self.checkpoints);
        }
        let output = (entry.implementation)(&inner, arguments)?;
        self.record(|| Step {
            operation,
            inputs: arguments.to_vec(),
            output: output.clone(),
            rule: None,
            certificate: None,
        });
        Ok(output)
    }

    /// Calls an operation by exact name; unknown names raise with suggestions.
    pub fn call_named(&self, name: &str, arguments: &[Value]) -> Result<Value, Error> {
        match self.operation(name) {
            Some(operation) => self.call(operation, arguments),
            None => {
                let suggestions = self.registry().suggest_operation(name);
                let message = match suggestions.as_slice() {
                    [] => format!("there is no operation named '{name}'"),
                    [only] => {
                        format!("there is no operation named '{name}'; did you mean '{only}'?")
                    }
                    several => format!(
                        "there is no operation named '{name}'; did you mean one of: {}?",
                        several
                            .iter()
                            .map(|s| format!("'{s}'"))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                };
                Err(Error::new(
                    ErrorKind::UnknownName {
                        name: name.to_string(),
                        suggestions,
                    },
                    message,
                ))
            }
        }
    }
}

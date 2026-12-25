use crate::hash::{ContentHasher, tag, value_tag};
use crate::node::Node;
use crate::{Ctx, Error, ErrorKind, OperationId, Settings, Value};

impl<'w> Ctx<'w> {
    /// The content hash of a node about to be interned. Its children,
    /// symbol, function, or pending entry must already exist.
    pub(crate) fn node_hash(&self, node: &Node) -> Result<u128, Error> {
        let child = |e| self.record_of(e).map(|record| record.hash());
        let hasher = match node {
            Node::Integer(value) => {
                let mut hasher = ContentHasher::new(tag::INTEGER);
                hasher.integer(value);
                hasher
            }
            Node::Rational(value) => return Ok(rational_hash(value)),
            Node::Symbol { id, .. } => {
                let mut hasher = ContentHasher::new(tag::SYMBOL);
                let record = self
                    .store()
                    .symbol(*id)
                    .ok_or_else(|| internal("unknown symbol"))?;
                hasher.u128(record.hash);
                hasher
            }
            Node::Function(id) => {
                let mut hasher = ContentHasher::new(tag::FUNCTION);
                hasher.u128(self.function_hash(*id)?);
                hasher
            }
            Node::Slot(index) => {
                let mut hasher = ContentHasher::new(tag::SLOT);
                hasher.u32(*index);
                hasher
            }
            Node::Lambda { arity, body } => {
                let mut hasher = ContentHasher::new(tag::LAMBDA);
                hasher.u32(*arity);
                hasher.u128(child(*body)?);
                hasher
            }
            Node::Call {
                function,
                arguments,
            } => return self.call_hash(*function, arguments),
            Node::Apply { head, arguments } => {
                let mut hasher = ContentHasher::new(tag::APPLY);
                hasher.u128(child(*head)?);
                hasher.length(arguments.len());
                for argument in arguments.iter() {
                    hasher.u128(child(*argument)?);
                }
                hasher
            }
            Node::Guarded { value, conditions } => return self.guarded_hash(*value, conditions),
            Node::Operator { name, formula } => {
                let mut hasher = ContentHasher::new(tag::OPERATOR);
                hasher.byte(u8::from(name.is_some()));
                if let Some(name) = name {
                    hasher.text(name);
                }
                hasher.u128(child(*formula)?);
                hasher
            }
            Node::Pending(id) => {
                let mut hasher = ContentHasher::new(tag::PENDING);
                let entry = self
                    .store()
                    .pending(*id)
                    .ok_or_else(|| internal("unknown pending value"))?;
                hasher.u128(entry.key);
                hasher
            }
        };
        Ok(hasher.finish())
    }

    /// The content hash of `function(arguments)`, without building the node.
    pub(crate) fn call_hash(
        &self,
        function: crate::FunctionId,
        arguments: &[crate::Expr],
    ) -> Result<u128, Error> {
        let entry = self
            .registry()
            .function_entry(function)
            .ok_or_else(|| internal("unregistered function"))?;
        self.call_hash_from(entry.call_prefix, arguments)
    }

    /// [`call_hash`](Self::call_hash), from the function's saved prefix.
    #[inline]
    pub(crate) fn call_hash_from(
        &self,
        prefix: u128,
        arguments: &[crate::Expr],
    ) -> Result<u128, Error> {
        let mut hasher = ContentHasher::resume(prefix);
        hasher.length(arguments.len());
        for &argument in arguments {
            hasher.u128(self.record_of(argument)?.hash());
        }
        Ok(hasher.finish())
    }

    /// The content hash of `value` guarded by `conditions`, without
    /// building the node.
    pub(crate) fn guarded_hash(
        &self,
        value: crate::Expr,
        conditions: &[crate::Expr],
    ) -> Result<u128, Error> {
        let mut hasher = ContentHasher::new(tag::GUARDED);
        hasher.u128(self.record_of(value)?.hash());
        hasher.length(conditions.len());
        for &condition in conditions {
            hasher.u128(self.record_of(condition)?.hash());
        }
        Ok(hasher.finish())
    }

    fn function_hash(&self, id: crate::FunctionId) -> Result<u128, Error> {
        self.registry()
            .function_entry(id)
            .map(|entry| entry.hash)
            .ok_or_else(|| internal("unregistered function"))
    }

    fn hash_value(&self, hasher: &mut ContentHasher, value: &Value) -> Result<(), Error> {
        match value {
            Value::Expr(e) => {
                hasher.byte(value_tag::EXPR);
                hasher.u128(self.record_of(*e)?.hash());
            }
            Value::Bool(b) => {
                hasher.byte(value_tag::BOOL);
                hasher.byte(u8::from(*b));
            }
            Value::Truth(truth) => {
                hasher.byte(value_tag::TRUTH);
                match truth {
                    crate::Truth::True => hasher.byte(0),
                    crate::Truth::False => hasher.byte(1),
                    crate::Truth::Unknown => hasher.byte(2),
                    crate::Truth::UnknownWith(part) => {
                        hasher.byte(3);
                        hasher.u128(self.record_of(*part)?.hash());
                    }
                }
            }
            Value::Integer(integer) => {
                hasher.byte(value_tag::INTEGER);
                hasher.integer(integer);
            }
            Value::Text(text) => {
                hasher.byte(value_tag::TEXT);
                hasher.text(text);
            }
            Value::List(values) => {
                hasher.byte(value_tag::LIST);
                hasher.length(values.len());
                for value in values {
                    self.hash_value(hasher, value)?;
                }
            }
            Value::Certificate(certificate) => {
                hasher.byte(value_tag::CERTIFICATE);
                let kind = self
                    .registry()
                    .certificate_kind_descriptor(certificate.kind)
                    .ok_or_else(|| internal("unregistered certificate kind"))?;
                hasher.text(&kind.name);
                hasher.u32(kind.format_version);
                hasher.u128(self.record_of(certificate.claim)?.hash());
                hasher.length(certificate.payload.len());
                for e in &certificate.payload {
                    hasher.u128(self.record_of(*e)?.hash());
                }
                hasher.length(certificate.cites.len());
                for theorem in &certificate.cites {
                    hasher.text(&theorem.0);
                }
            }
            Value::Nothing => hasher.byte(value_tag::NOTHING),
            // Callbacks do not participate in a result-cache or pending key.
            // No address or host-dependent data enters the invocation key.
            Value::CostFunction(_) => hasher.byte(255),
        }
        Ok(())
    }

    fn hash_call(
        &self,
        hasher: &mut ContentHasher,
        operation: OperationId,
        arguments: &[Value],
    ) -> Result<(), Error> {
        let registry = self.registry();
        registry
            .operation_entry(operation)
            .ok_or_else(|| internal("unknown operation"))?;
        hasher.text(registry.operation_name(operation));
        self.hash_arguments(hasher, arguments)
    }

    fn hash_arguments(&self, hasher: &mut ContentHasher, arguments: &[Value]) -> Result<(), Error> {
        hasher.length(arguments.len());
        for argument in arguments {
            self.hash_value(hasher, argument)?;
        }
        Ok(())
    }

    /// The content key of an operation call: its name and its arguments'
    /// structure. Also checks every handle among the arguments.
    #[inline(always)]
    pub(crate) fn invocation_key(
        &self,
        operation: OperationId,
        prefix: u128,
        arguments: &[Value],
    ) -> Result<u128, Error> {
        let mut hasher = if prefix == 0 {
            let mut hasher = ContentHasher::new(tag::INVOCATION);
            hasher.text(self.registry().operation_name(operation));
            hasher
        } else {
            ContentHasher::resume(prefix)
        };
        self.hash_arguments(&mut hasher, arguments)?;
        Ok(hasher.finish())
    }

    /// The cache key of an operation call: its name, its arguments'
    /// structure, and the settings that can change its result (see
    /// [`Settings::result_key`](crate::Settings::result_key)). Stable across
    /// workspaces, runs, and machines for the same engine build; a cache
    /// adds the build's identity. Raises for a handle not valid here.
    pub fn cache_key(&self, operation: OperationId, arguments: &[Value]) -> Result<u128, Error> {
        let mut hasher = ContentHasher::new(tag::CACHE_KEY);
        self.hash_call(&mut hasher, operation, arguments)?;
        hasher.result_settings(&self.settings);
        Ok(hasher.finish())
    }

    /// The content key of a pending value: the call and the captured settings
    /// that can change its result (a pending value keeps its settings for
    /// life; limits come from the run that forces it).
    pub(crate) fn pending_key(
        &self,
        operation: OperationId,
        arguments: &[Value],
        settings: &Settings,
        stop: Option<&str>,
    ) -> Result<u128, Error> {
        fn contains_callback(value: &Value) -> bool {
            match value {
                Value::CostFunction(_) => true,
                Value::List(items) => items.iter().any(contains_callback),
                _ => false,
            }
        }
        if arguments.iter().any(contains_callback) {
            return Err(Error::new(
                ErrorKind::InvalidArgument {
                    parameter: "cost".to_owned(),
                },
                "a callable cost needs an eager simplification",
            ));
        }
        let mut hasher = ContentHasher::new(tag::PENDING_SPEC);
        self.hash_call(&mut hasher, operation, arguments)?;
        hasher.result_settings(settings);
        if let Some(stop) = stop {
            hasher.text(stop);
        }
        Ok(hasher.finish())
    }
}

/// The content hash of a rational's node.
pub(crate) fn rational_hash(value: &verin_arithmetic::Rational) -> u128 {
    let mut hasher = ContentHasher::new(tag::RATIONAL);
    hasher.integer(value.numerator());
    hasher.integer(value.denominator());
    hasher.finish()
}

pub(crate) fn internal(what: &str) -> Error {
    Error::new(
        ErrorKind::Internal,
        format!("internal error: {what}; please report this bug"),
    )
}

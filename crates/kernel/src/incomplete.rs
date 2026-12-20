//! A stopped operation can publish a valid mathematical value without
//! claiming that its search finished. Mathematics uses the first argument
//! of this presentation view; diagnostics see the wrapper itself.

use crate::{
    Ctx, Decorations, Error, ErrorKind, Expr, FactBits, FunctionDescriptor, FunctionProperties,
    NodeView, PropertyValue, RegistrationError, RegistryBuilder,
};

const BEST_HINT: &str = "incomplete_best_hint";
const REASON: &str = "unevaluated_operation";

/// Which resource prevented an operation from completing its search.
#[doc(hidden)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IncompleteLimit {
    Time,
    Memory,
    Branches,
}

impl IncompleteLimit {
    pub fn reason(self) -> &'static str {
        match self {
            Self::Time => "time_limit",
            Self::Memory => "memory_limit",
            Self::Branches => "branch_limit",
        }
    }

    fn head(self, operation: &str) -> String {
        format!(
            "best_{}_{}",
            operation.replace('_', "__").replace('.', "_"),
            self.reason()
        )
    }
}

/// The mathematical value and diagnostic data of a stopped search.
#[doc(hidden)]
pub struct IncompleteBest<'w> {
    pub value: Expr,
    pub reason: &'w str,
    pub hint: &'w str,
}

/// Register the two ways an operation can stop at a justified best value.
#[doc(hidden)]
pub fn register_incomplete_best(
    builder: &mut RegistryBuilder,
    operation: &str,
    hint: &str,
) -> Result<(), RegistrationError> {
    for limit in [IncompleteLimit::Time, IncompleteLimit::Memory] {
        limit.register(builder, operation, hint)?;
    }
    Ok(())
}

impl IncompleteLimit {
    /// Register this specific stop without adding unrelated presentation heads.
    #[doc(hidden)]
    pub fn register(
        self,
        builder: &mut RegistryBuilder,
        operation: &str,
        hint: &str,
    ) -> Result<(), RegistrationError> {
        let reason = builder.property_key(REASON);
        let advice = builder.property_key(BEST_HINT);
        let head = builder.function(FunctionDescriptor {
            name: self.head(operation),
            decorations: Decorations::default(),
            arity: Some(1),
            properties: FunctionProperties {
                holds_arguments: true,
                keeps_argument_guards: true,
                ..FunctionProperties::default()
            },
            construct: None,
            facts: Some(|ctx, _, args| {
                let mut facts = ctx
                    .record_of(args[0])
                    .expect("checked argument")
                    .facts
                    .clone();
                facts.bits.0 |= FactBits::PRESENTATION;
                facts
            }),
        })?;
        builder.function_property(head, reason, PropertyValue::Text(self.reason().into()))?;
        builder.function_property(head, advice, PropertyValue::Text(hint.into()))
    }
}

impl<'w> Ctx<'w> {
    /// Publish `best`, already proved equivalent to the input, after a
    /// resource stop. Do not use this for cancellation or unproved proposals.
    #[doc(hidden)]
    pub fn incomplete_best(
        &self,
        operation: &str,
        best: Expr,
        limit: IncompleteLimit,
    ) -> Result<Expr, Error> {
        let head = self
            .registry()
            .function(&limit.head(operation))
            .ok_or_else(|| {
                Error::new(
                    ErrorKind::Internal,
                    format!("missing best-result registration for `{operation}`"),
                )
            })?;
        self.construct(head, &[best])
    }

    /// Identify a best-result view, without forcing it or checking the run.
    #[doc(hidden)]
    pub fn incomplete_best_info(&self, expr: Expr) -> Result<Option<IncompleteBest<'w>>, Error> {
        let record = self.record_of(expr)?;
        if !record.facts.bits.contains(FactBits::PRESENTATION) {
            return Ok(None);
        }
        let NodeView::Call {
            function,
            arguments: [value],
        } = record.node.view()
        else {
            return Ok(None);
        };
        let property = |key| {
            self.registry()
                .property_key(key)
                .and_then(|key| self.property(function, key))
        };
        Ok(match (property(REASON), property(BEST_HINT)) {
            (Some(PropertyValue::Text(reason)), Some(PropertyValue::Text(hint))) => {
                Some(IncompleteBest {
                    value: *value,
                    reason,
                    hint,
                })
            }
            _ => None,
        })
    }
}

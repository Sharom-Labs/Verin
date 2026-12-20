//! The functions this crate registers: `pattern_variable` and `rule`.
//!
//! - `pattern_variable(name, domain, matches, default)`: a placeholder. The
//!   name is an integer encoding of its text (see [`crate::names`]) while
//!   the placeholder is free, and a `Slot` once a rule binds it. Absent
//!   constraints are the empty `tuple()`.
//! - `rule(lambda(n, tuple(pattern, becomes, condition)))`: a rule binds its
//!   `n` placeholders like a lambda binds its parameters, so two rules that
//!   differ only in placeholder names are the same node.

use std::sync::Mutex;

use verin_kernel::{
    BuiltinFunction, Ctx, Decorations, Error, ErrorKind, Expr, FactBits, Facts, FunctionDescriptor,
    FunctionId, FunctionProperties, RegistrationError, RegistryBuilder,
};

pub(crate) const PATTERN_VARIABLE: &str = "pattern_variable";
pub(crate) const SEQUENCE_PATTERN_VARIABLE: &str = "sequence_pattern_variable";
pub(crate) const RULE: &str = "rule";

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.function(FunctionDescriptor {
        name: PATTERN_VARIABLE.into(),
        decorations: Decorations::default(),
        arity: Some(4),
        properties: FunctionProperties {
            holds_arguments: true,
            ..FunctionProperties::default()
        },
        construct: None,
        facts: Some(pattern_variable_facts),
    })?;
    builder.function(FunctionDescriptor {
        name: SEQUENCE_PATTERN_VARIABLE.into(),
        decorations: Decorations::default(),
        arity: Some(2),
        properties: FunctionProperties {
            holds_arguments: true,
            ..FunctionProperties::default()
        },
        construct: None,
        facts: Some(|_, _, _| {
            let mut facts = Facts::default();
            facts.bits.0 |= FactBits::HAS_PATTERN_VARIABLE;
            facts
        }),
    })?;
    builder.function(FunctionDescriptor {
        name: RULE.into(),
        decorations: Decorations::default(),
        arity: Some(1),
        properties: FunctionProperties {
            holds_arguments: true,
            ..FunctionProperties::default()
        },
        construct: None,
        facts: None,
    })?;
    Ok(())
}

/// A placeholder carries the facts of its domain inside its rule, so
/// construction treats `a` with `domain=Reals` as a real number, and marks
/// everything above it as containing a pattern variable.
fn pattern_variable_facts(ctx: &Ctx<'_>, _function: FunctionId, arguments: &[Expr]) -> Facts {
    let mut facts = match arguments.get(1) {
        Some(&domain) if !is_absent(ctx, domain) => {
            ctx.domain_facts(domain).ok().flatten().unwrap_or_default()
        }
        _ => Facts::default(),
    };
    facts.domain.custom = None;
    facts.bits.0 |= FactBits::HAS_PATTERN_VARIABLE;
    facts
}

/// Whether `e` is the empty `tuple()` that marks an absent constraint.
pub(crate) fn is_absent(ctx: &Ctx<'_>, e: Expr) -> bool {
    matches!(
        ctx.view(e),
        Ok(verin_kernel::NodeView::Call { function, arguments })
            if function == BuiltinFunction::Tuple.id() && arguments.is_empty()
    )
}

/// The identifiers of this crate's functions in one registry.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Functions {
    pub(crate) pattern_variable: FunctionId,
    pub(crate) sequence_pattern_variable: FunctionId,
    pub(crate) rule: FunctionId,
}

/// Looked up by name once per registry: name lookups allocate.
static CACHE: Mutex<Option<(u64, Functions)>> = Mutex::new(None);

impl Functions {
    pub(crate) fn is_placeholder(self, f: FunctionId) -> bool {
        f == self.pattern_variable || f == self.sequence_pattern_variable
    }

    pub(crate) fn of(ctx: &Ctx<'_>) -> Result<Functions, Error> {
        let registry = ctx.registry();
        let mut cache = CACHE
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        if let Some((id, functions)) = *cache
            && id == registry.id()
        {
            return Ok(functions);
        }
        let find = |name: &str| {
            registry.function(name).ok_or_else(|| {
                Error::new(
                    ErrorKind::Internal,
                    format!("'{name}' is not registered; register verin-rewriting"),
                )
            })
        };
        let functions = Functions {
            pattern_variable: find(PATTERN_VARIABLE)?,
            sequence_pattern_variable: find(SEQUENCE_PATTERN_VARIABLE)?,
            rule: find(RULE)?,
        };
        *cache = Some((registry.id(), functions));
        Ok(functions)
    }
}

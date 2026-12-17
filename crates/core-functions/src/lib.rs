//! Construction over finite complex scalars. See docs/design/core-function-rules.md.
mod add;
mod exact;
mod facts;
mod guards;
mod multiply;
mod power;

use cedar_kernel::{
    BuiltinFunction, Commutativity, Decorations, Error, Expr, FunctionDescriptor,
    FunctionProperties, Identity, RegistrationError, RegistryBuilder, RuleOutcome,
};

/// Install the scalar arithmetic rules and the unevaluated condition vocabulary.
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    use BuiltinFunction::*;
    for (function, name, arity) in [
        (Add, "add", None),
        (Multiply, "multiply", None),
        (Power, "power", Some(2)),
        (Equal, "equal", Some(2)),
        (NotEqual, "not_equal", Some(2)),
        (Less, "less", Some(2)),
        (LessOrEqual, "less_or_equal", Some(2)),
        (Greater, "greater", Some(2)),
        (GreaterOrEqual, "greater_or_equal", Some(2)),
        (Element, "element", Some(2)),
        (And, "and", None),
        (Or, "or", None),
        (Not, "not", Some(1)),
        (Implies, "implies", Some(2)),
        (ForAll, "for_all", None),
        (Exists, "exists", None),
        (True, "true", Some(0)),
        (False, "false", Some(0)),
        (Tuple, "tuple", None),
        (Hold, "hold", Some(1)),
    ] {
        let mut descriptor = FunctionDescriptor {
            name: name.into(),
            arity,
            decorations: Decorations::default(),
            properties: FunctionProperties::default(),
            construct: None,
            facts: None,
        };
        match function {
            Add | Multiply => {
                descriptor.properties = FunctionProperties {
                    associative: true,
                    commutativity: Commutativity::AmongScalars,
                    identity: Some(Identity::Integer(if function == Add { 0 } else { 1 })),
                    holds_arguments: false,
                };
                descriptor.construct = Some(if function == Add {
                    add::construct
                } else {
                    multiply::construct
                });
                descriptor.facts = Some(facts::compute);
            }
            Power => {
                descriptor.construct = Some(power::construct);
                descriptor.facts = Some(facts::compute);
            }
            Hold | Tuple | ForAll | Exists => descriptor.properties.holds_arguments = true,
            _ => {}
        }
        builder.builtin_function(function, descriptor)?;
    }
    Ok(())
}

fn finish(arguments: Vec<Expr>, changed: bool) -> Result<RuleOutcome, Error> {
    match arguments.as_slice() {
        [only] => Ok(RuleOutcome::Replace(*only)),
        _ if changed => Ok(RuleOutcome::Rebuild(arguments)),
        _ => Ok(RuleOutcome::Keep),
    }
}

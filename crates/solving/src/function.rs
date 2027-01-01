//! The two functions `solve` registers:
//!
//! - `solution(equations, unknowns, cases)`: the value `solve` returns.
//!   `equations` is a tuple of equations, `unknowns` a tuple of the
//!   unknowns, and `cases` the solution set: a set (one case for every
//!   parameter value) or a piecewise value whose branches are sets under
//!   conditions on the parameters that cover every value without overlap.
//!   Guards stay on their arguments.
//! - `solve(equations, unknowns)`: the unevaluated solution set, an
//!   operation's unevaluated result (`is_complete` reads the registry
//!   property): what a case holds where no method found the solutions.

use verin_kernel::{
    Ctx, Decorations, Error, Expr, FunctionDescriptor, FunctionProperties, PropertyValue,
    RegistrationError, RegistryBuilder, SymbolBinding,
};
use verin_rewriting::UNEVALUATED_OPERATION;

/// The function of a solution value (name proposed).
pub const SOLUTION: &str = "solution";
/// The function of an unevaluated solution set (name proposed).
pub const UNSOLVED: &str = "solve";

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.function(FunctionDescriptor {
        name: SOLUTION.into(),
        decorations: Decorations::default(),
        arity: Some(3),
        properties: FunctionProperties {
            keeps_argument_guards: true,
            binds_symbols: Some(SymbolBinding::SecondTuple),
            ..FunctionProperties::default()
        },
        construct: None,
        facts: None,
    })?;
    let id = builder.function(FunctionDescriptor {
        name: UNSOLVED.into(),
        decorations: Decorations::default(),
        arity: Some(2),
        properties: FunctionProperties {
            keeps_argument_guards: true,
            binds_symbols: Some(SymbolBinding::SecondTuple),
            ..FunctionProperties::default()
        },
        construct: None,
        facts: None,
    })?;
    let key = builder.property_key(UNEVALUATED_OPERATION);
    builder.function_property(id, key, PropertyValue::Flag(true))?;
    Ok(())
}

/// `solve(equations, unknowns)`, unevaluated.
pub(crate) fn unsolved(
    ctx: &Ctx<'_>,
    equations: &[Expr],
    unknowns: &[Expr],
) -> Result<Expr, Error> {
    let equations = crate::build::tuple(ctx, equations)?;
    let unknowns = crate::build::tuple(ctx, unknowns)?;
    crate::build::call(ctx, UNSOLVED, &[equations, unknowns])
}

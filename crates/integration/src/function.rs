//! The function `integral(f, x)`: the unevaluated result of `integrate`
//! when no method finds an antiderivative. It is an operation's
//! unevaluated result (`is_complete` reads the registry property), and
//! its derivative in `x` is `f` (in `verin-calculus`).

use verin_kernel::{
    Construction, Ctx, Decorations, Error, Expr, FunctionDescriptor, FunctionProperties, NodeView,
    PropertyValue, RegistrationError, RegistryBuilder, RuleOutcome, SymbolBinding,
};

/// The function's exact name (proposed).
pub const INTEGRAL: &str = "integral";

use verin_rewriting::UNEVALUATED_OPERATION;

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    let id = builder.function(FunctionDescriptor {
        name: INTEGRAL.into(),
        decorations: Decorations::default(),
        arity: None,
        properties: FunctionProperties {
            keeps_argument_guards: true,
            binds_symbols: Some(SymbolBinding::Antiderivative),
            ..Default::default()
        },
        construct: Some(validate),
        facts: None,
    })?;
    let key = builder.property_key(UNEVALUATED_OPERATION);
    builder.function_property(id, key, PropertyValue::Flag(true))?;
    Ok(())
}

/// `integral(f, x)`.
pub(crate) fn unevaluated(ctx: &Ctx<'_>, integrand: Expr, variable: Expr) -> Result<Expr, Error> {
    let function = ctx
        .registry()
        .function(INTEGRAL)
        .ok_or_else(|| crate::internal("the integral function is not registered"))?;
    ctx.construct(function, &[integrand, variable])
}

fn validate(call: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    match call.arguments() {
        [_, _] => Ok(RuleOutcome::Keep),
        [lambda, _, _]
            if matches!(
                call.ctx().view(*lambda)?,
                NodeView::Lambda { arity: 1.., .. }
            ) =>
        {
            Ok(RuleOutcome::Keep)
        }
        [body, variable, over] => Ok(RuleOutcome::Replace(crate::definite::named_node(
            call.ctx(),
            *body,
            *variable,
            *over,
        )?)),
        _ => Err(crate::invalid(
            "expression",
            "an integral needs an integrand and a variable, or a bound integrand and its region",
        )),
    }
}

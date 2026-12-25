//! Verin: links every area, runs their registrations, and re-exports the
//! public Rust API (the kernel's types, the execution types a host needs to
//! build a [`Run`], and the generated typed methods from `verin-api`).
//!
//! ```
//! use std::sync::Arc;
//!
//! use verin::*;
//!
//! let workspace = Workspace::new(verin::registry());
//! let run = Run::unlimited();
//! workspace.run(Arc::new(Settings::default()), &run, |ctx| {
//!     let x = ctx.symbol("x", SymbolOptions::default())?;
//!     ctx.simplify(x, SimplifyOptions::default())
//! })?;
//! # Ok::<(), Error>(())
//! ```

use std::sync::{Arc, OnceLock};

pub use verin_api::{Budget, IncompletePart, *};
#[doc(hidden)]
pub use verin_core_functions::decide;
#[doc(hidden)]
pub use verin_elementary_functions::{gaussian_number, gaussian_parts, is_imaginary_unit};
pub use verin_execution::{
    CancelToken, Clock, EngineMemory, Interrupt, InterruptKind, Limits, Run,
};
pub use verin_kernel::*;
#[doc(hidden)]
pub use verin_numeric::{
    APPROXIMATION, Arithmetic, COMPLEX_INTERVAL, Dyadic, FLOAT, float_dyadic, float_ratio,
    rounded_binary,
};
#[doc(hidden)]
pub use verin_rewriting::binder;

/// Format in the standard registry without staging a generic operation.
#[doc(hidden)]
pub fn format_expression(
    ctx: &Ctx<'_>,
    e: Expr,
    form: Option<ToTextForm>,
) -> Result<String, Error> {
    if ctx.recording() {
        return ctx.to_text(
            e,
            ToTextOptions {
                form,
                ..Default::default()
            },
        );
    }
    use verin_printing::Form;
    let mut out = String::new();
    let printed = ctx.check().map_err(Error::from).and_then(|()| {
        let style = match form {
            None => Form::OneLine,
            Some(ToTextForm::Code) => Form::Code,
            Some(ToTextForm::Pretty) => Form::Pretty,
            Some(ToTextForm::PrettyAscii) => Form::PrettyAscii,
            Some(ToTextForm::Latex) => Form::Latex,
        };
        verin_printing::write_text(ctx, e, style, &mut out)
    });
    match printed {
        Ok(()) => Ok(out),
        Err(error) => {
            let args = [
                Value::Expr(e),
                form.map_or(Value::Nothing, |f| Value::Text(f.name().into())),
            ];
            capture_interrupt(ctx, "to_text", &args, Err(error))?
                .into_typed(ctx, CallResultKind::Other)?;
            unreachable!("an interrupted text operation cannot produce a value");
        }
    }
}

/// Shared operator dispatch for shaped values in C and Python. Inspect shape
/// before forcing either operand: a pending inverse can then turn into a solve.
#[doc(hidden)]
pub fn matrix_binary(
    ctx: &Ctx<'_>,
    operation: Arithmetic,
    a: Expr,
    b: Expr,
) -> Result<Option<Expr>, Error> {
    use verin_linear_algebra::{GeometryArithmetic as G, geometry_binary};
    let (left, right) = (&ctx.facts(a)?.domain.shape, &ctx.facts(b)?.domain.shape);
    let op = match operation {
        Arithmetic::Add => G::Add,
        Arithmetic::Subtract => G::Subtract,
        Arithmetic::Multiply => G::Multiply,
        Arithmetic::Divide => G::Divide,
        Arithmetic::Power => G::Power,
    };
    if [left, right]
        .into_iter()
        .any(|s| s.as_ref().is_some_and(|s| s.0.len() == 2))
        && let Some(value) = verin_linear_algebra::transform_binary(ctx, op, a, b)?
    {
        return Ok(Some(value));
    }
    if [left, right]
        .into_iter()
        .any(|shape| shape.as_ref().is_some_and(|s| s.0.len() == 1))
        && let Some(value) = geometry_binary(ctx, op, a, b)?
    {
        return Ok(Some(value));
    }
    if left.is_some() || right.is_some() {
        let value = match operation {
            Arithmetic::Multiply => ctx.matrix_multiply(a, b, Default::default())?,
            Arithmetic::Add => ctx.matrix_add(a, b, Default::default())?,
            Arithmetic::Subtract => ctx.matrix_add(
                a,
                ctx.matrix_multiply(ctx.integer(Integer::from_i64(-1))?, b, Default::default())?,
                Default::default(),
            )?,
            Arithmetic::Power => {
                let NodeView::Integer(n) = ctx.view(ctx.force_tree(b)?)? else {
                    return Err(Error::new(
                        ErrorKind::InvalidArgument {
                            parameter: "exponent".into(),
                        },
                        "use an integer matrix exponent",
                    ));
                };
                ctx.matrix_power(a, n, Default::default())?
            }
            Arithmetic::Divide => ctx.matrix_multiply(
                a,
                ctx.power(b, ctx.integer(Integer::from_i64(-1))?)?,
                Default::default(),
            )?,
        };
        return Ok(Some(value));
    }
    Ok(None)
}

/// The process registry: every crate's registrations, frozen once and
/// shared by every workspace.
///
/// Panics if a registration fails or a declared operation does not have
/// exactly one implementation: both are bugs in Verin, found by the first
/// test that builds the registry.
pub fn registry() -> Arc<Registry> {
    static REGISTRY: OnceLock<Arc<Registry>> = OnceLock::new();
    REGISTRY
        .get_or_init(|| {
            match registry_builder().and_then(|builder| builder.finish_prevalidated(&STATIC_INDEX))
            {
                Ok(registry) => Arc::new(registry),
                Err(error) => panic!("the Verin registry failed to build: {error:?}"),
            }
        })
        .clone()
}

/// Builds a fresh registry (not cached). [`registry`] is the cached one;
/// this exists for tests of the registration itself.
pub fn build_registry() -> Result<Registry, RegistrationError> {
    let builder = registry_builder()?;
    builder.validate_static_index(&STATIC_INDEX)?;
    let mut operations = verin_api::declared_operations();
    operations.extend([
        verin_api::BUDGETED_PENDING_OPERATION,
        verin_integration::CURVE_PULLBACK,
        verin_integration::ENDPOINT_DERIVATIVE,
        verin_integration::INTEGRAL_ATTEMPTS,
    ]);
    builder.finish(&operations)
}

fn registry_builder() -> Result<RegistryBuilder, RegistrationError> {
    let mut builder = RegistryBuilder::new();
    for register in REGISTRATIONS {
        register(&mut builder)?;
    }
    for operation in verin_api::cacheable_operations() {
        builder.cacheable(operation);
    }
    Ok(builder)
}

// The order matches registration below, so both builders assign the same IDs.
const STATIC_AREAS: &[&[StaticNotations]] = &[
    verin_elementary_functions::STATIC_NOTATIONS,
    verin_sets::STATIC_NOTATIONS,
    verin_linear_algebra::STATIC_NOTATIONS,
    verin_calculus::STATIC_NOTATIONS,
];
const STATIC_ROWS: usize = static_row_count(STATIC_AREAS);
const STATIC_SLOTS: usize = (4 * STATIC_ROWS).next_power_of_two();
static STATIC_INDEX: StaticCatalogueIndex<STATIC_ROWS, STATIC_SLOTS> =
    StaticCatalogueIndex::new(STATIC_AREAS);

type Registration = fn(&mut RegistryBuilder) -> Result<(), RegistrationError>;

/// Every crate's `register`, bottom up. Add a crate here when it starts
/// registering something.
const REGISTRATIONS: &[Registration] = &[
    verin_core_functions::register,
    verin_elementary_functions::register,
    verin_sets::register,
    verin_sets::register_operations,
    verin_units::register,
    verin_conditions::register,
    verin_algebra::register,
    verin_algebraic_numbers::register,
    verin_linear_algebra::register,
    verin_calculus::register,
    verin_solving::register,
    verin_integration::register,
    verin_rewriting::register,
    verin_api::register_incomplete_calls,
    verin_simplification::register,
    verin_printing::register_standard,
    verin_parsing::register,
    verin_numeric::register,
    verin_number_theory::register,
    verin_checking::register,
];

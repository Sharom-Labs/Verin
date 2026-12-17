use std::sync::Arc;

use cedar_execution::Run;
use cedar_kernel::*;

pub fn registry() -> Arc<Registry> {
    static REGISTRY: std::sync::OnceLock<Arc<Registry>> = std::sync::OnceLock::new();
    REGISTRY
        .get_or_init(|| {
            let mut builder = RegistryBuilder::new();
            cedar_core_functions::register(&mut builder).unwrap();
            cedar_elementary_functions::register(&mut builder).unwrap();
            cedar_sets::register(&mut builder).unwrap();
            cedar_units::register(&mut builder).unwrap();
            cedar_printing::register(&mut builder).unwrap();
            cedar_parsing::register(&mut builder).unwrap();
            let declared = [
                &["parse", "to_text"],
                cedar_elementary_functions::OPERATIONS,
                cedar_units::OPERATIONS,
            ]
            .concat();
            Arc::new(builder.finish(&declared).unwrap())
        })
        .clone()
}

/// Runs `body` in a fresh, measured workspace with core functions,
/// elementary functions, sets, and units.
pub fn with_ctx<R>(body: impl FnOnce(&Ctx<'_>) -> Result<R, Error>) -> R {
    let test = cedar_test_support::start();
    let workspace = Workspace::new(registry());
    test.track_engine_memory(workspace.engine_memory());
    let run = Run::unlimited();
    let result = workspace
        .run(Arc::new(Settings::default()), &run, body)
        .unwrap();
    drop(workspace);
    test.finish();
    result
}

pub fn int(ctx: &Ctx<'_>, value: i64) -> Expr {
    ctx.integer(Integer::from_i64(value)).unwrap()
}

pub fn fraction(ctx: &Ctx<'_>, numerator: i64, denominator: i64) -> Expr {
    let value = Rational::new(
        Integer::from_i64(numerator),
        Integer::from_i64(denominator),
        ctx.run(),
    )
    .unwrap();
    ctx.rational(value).unwrap()
}

pub fn unit(ctx: &Ctx<'_>, name: &str) -> Expr {
    cedar_units::unit(ctx, name).unwrap()
}

pub fn divide(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    ctx.multiply(a, ctx.power(b, int(ctx, -1))?)
}

pub fn product(ctx: &Ctx<'_>, factors: &[Expr]) -> Result<Expr, Error> {
    let mut result = int(ctx, 1);
    for &factor in factors {
        result = ctx.multiply(result, factor)?;
    }
    Ok(result)
}

pub fn set(ctx: &Ctx<'_>, name: &str) -> Expr {
    let function = ctx.registry().function(name).unwrap();
    ctx.construct(function, &[]).unwrap()
}

/// A symbol whose domain is a quantity kind's set.
pub fn quantity(ctx: &Ctx<'_>, name: &str, kind: &str) -> Result<Expr, Error> {
    let domain = cedar_units::quantity_kind(ctx, kind)?;
    ctx.symbol(
        name,
        SymbolOptions {
            domain: Some(domain),
            ..SymbolOptions::default()
        },
    )
}

pub fn dimension(ctx: &Ctx<'_>, e: Expr) -> Option<cedar_units::Dimension> {
    cedar_units::dimension_of(ctx, e).unwrap()
}

/// Exponents of length, mass, time, current, temperature, amount, and
/// luminous intensity.
pub fn dimension_from(exponents: [i32; 7]) -> cedar_units::Dimension {
    cedar_units::Dimension::from_integers(exponents)
}

pub fn is_dimension_error(error: &Error) -> bool {
    matches!(&error.kind, ErrorKind::InvalidArgument { parameter } if parameter == "dimension")
}

/// A small deterministic generator (xorshift).
pub struct Random(u64);

impl Random {
    pub fn new(seed: u64) -> Random {
        Random(seed.max(1))
    }

    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    pub fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }

    pub fn exponent(&mut self) -> i32 {
        self.below(7) as i32 - 3
    }
}

pub fn text(ctx: &Ctx<'_>, e: Expr, form: cedar_printing::Form) -> String {
    let mut out = String::new();
    cedar_printing::write_text(ctx, e, form, &mut out).unwrap();
    out
}

pub fn parse(ctx: &Ctx<'_>, text: &str) -> Result<Expr, Error> {
    cedar_parsing::parse(ctx, text, false)
}

//! Shared helpers: a registry with arithmetic, sets, and test functions; a
//! measured workspace; builders; a seeded generator.

use std::sync::{Arc, Mutex};

use verin_execution::Run;
use verin_kernel::*;
use verin_rewriting::{PatternVariableOptions, RuleEntry, RuleSet};

/// Unknown functions for tests: `f`, `g`, `h` (one argument or more), and
/// `integrate` (two arguments), plus `log` on its built-in identifier.
pub const TEST_FUNCTIONS: &[&str] = &["f", "g", "h", "k", "integrate"];

/// Test functions are complex-valued wherever defined, as a user-declared
/// function would be, so default (complex) placeholders match their calls.
fn complex_valued(_ctx: &Ctx<'_>, _function: FunctionId, _arguments: &[Expr]) -> Facts {
    Facts {
        domain: DomainFact {
            standard: StandardDomain(
                StandardDomain::COMPLEXES | StandardDomain::EXTENDED_COMPLEXES,
            ),
            shape: None,
            custom: None,
        },
        bits: FactBits(FactBits::SCALAR),
        slots: Vec::new(),
    }
}

fn plain(name: &str) -> FunctionDescriptor {
    FunctionDescriptor {
        name: name.into(),
        decorations: Decorations::default(),
        arity: None,
        properties: FunctionProperties::default(),
        construct: None,
        facts: Some(complex_valued),
    }
}

pub fn build_registry(extra_functions: usize) -> Arc<Registry> {
    let mut builder = RegistryBuilder::new();
    verin_core_functions::register(&mut builder).unwrap();
    verin_sets::register(&mut builder).unwrap();
    verin_rewriting::register(&mut builder).unwrap();
    for name in TEST_FUNCTIONS {
        builder.function(plain(name)).unwrap();
    }
    let mut chain = plain("chain");
    chain.properties.associative = true;
    builder.function(chain).unwrap();
    builder
        .builtin_function(BuiltinFunction::Log, plain("log"))
        .unwrap();
    // Calls that bind symbols, as calculus and solving register them.
    for (name, binding) in [
        ("limit", SymbolBinding::Second { fewest: 3, most: 4 }),
        ("integral", SymbolBinding::Antiderivative),
        ("solve", SymbolBinding::SecondTuple),
    ] {
        let mut descriptor = plain(name);
        descriptor.properties.binds_symbols = Some(binding);
        builder.function(descriptor).unwrap();
    }
    // An operation's unevaluated result, as `integrate` will return.
    let unsolved = builder.function(plain("unsolved")).unwrap();
    let key = builder.property_key(verin_rewriting::UNEVALUATED_OPERATION);
    builder
        .function_property(unsolved, key, PropertyValue::Flag(true))
        .unwrap();
    for index in 0..extra_functions {
        builder.function(plain(&format!("u{index}"))).unwrap();
    }
    Arc::new(builder.finish(verin_rewriting::OPERATION_NAMES).unwrap())
}

pub fn registry() -> Arc<Registry> {
    static REGISTRY: std::sync::OnceLock<Arc<Registry>> = std::sync::OnceLock::new();
    REGISTRY.get_or_init(|| build_registry(0)).clone()
}

/// Runs `body` in a fresh, measured workspace.
pub fn with_ctx<R>(body: impl FnOnce(&Ctx<'_>) -> Result<R, Error>) -> R {
    with_settings(Settings::default(), body)
}

pub fn with_settings<R>(settings: Settings, body: impl FnOnce(&Ctx<'_>) -> Result<R, Error>) -> R {
    let test = verin_test_support::start();
    let workspace = Workspace::new(registry());
    test.track_engine_memory(workspace.engine_memory());
    let run = Run::unlimited();
    let result = workspace.run(Arc::new(settings), &run, body).unwrap();
    drop(workspace);
    test.finish();
    result
}

pub fn int(ctx: &Ctx<'_>, value: i64) -> Expr {
    ctx.integer(Integer::from_i64(value)).unwrap()
}

pub fn symbol(ctx: &Ctx<'_>, name: &str) -> Expr {
    ctx.symbol(name, SymbolOptions::default()).unwrap()
}

pub fn set(ctx: &Ctx<'_>, name: &str) -> Expr {
    let function = ctx.registry().function(name).unwrap();
    ctx.construct(function, &[]).unwrap()
}

/// A symbol declared in the standard set `domain`.
pub fn member(ctx: &Ctx<'_>, name: &str, domain: &str) -> Expr {
    let options = SymbolOptions {
        domain: Some(set(ctx, domain)),
        ..SymbolOptions::default()
    };
    ctx.symbol(name, options).unwrap()
}

pub fn call(ctx: &Ctx<'_>, name: &str, arguments: &[Expr]) -> Expr {
    let function = ctx.registry().function(name).unwrap();
    ctx.construct(function, arguments).unwrap()
}

pub fn function(ctx: &Ctx<'_>, name: &str) -> Expr {
    let function = ctx.registry().function(name).unwrap();
    ctx.function_value(function).unwrap()
}

pub fn add(ctx: &Ctx<'_>, items: &[Expr]) -> Expr {
    ctx.construct_builtin(BuiltinFunction::Add, items).unwrap()
}

pub fn multiply(ctx: &Ctx<'_>, items: &[Expr]) -> Expr {
    ctx.construct_builtin(BuiltinFunction::Multiply, items)
        .unwrap()
}

pub fn power(ctx: &Ctx<'_>, base: Expr, exponent: Expr) -> Expr {
    ctx.power(base, exponent).unwrap()
}

pub fn relation(ctx: &Ctx<'_>, function: BuiltinFunction, left: Expr, right: Expr) -> Expr {
    ctx.construct_builtin(function, &[left, right]).unwrap()
}

pub fn placeholder(ctx: &Ctx<'_>, name: &str) -> Expr {
    verin_rewriting::pattern_variable(ctx, name, PatternVariableOptions::default()).unwrap()
}

/// A placeholder with a default value.
pub fn optional(ctx: &Ctx<'_>, name: &str, default: i64) -> Expr {
    let options = PatternVariableOptions {
        default: Some(int(ctx, default)),
        ..PatternVariableOptions::default()
    };
    verin_rewriting::pattern_variable(ctx, name, options).unwrap()
}

pub fn placeholder_in(ctx: &Ctx<'_>, name: &str, domain: &str) -> Expr {
    let options = PatternVariableOptions {
        domain: Some(set(ctx, domain)),
        ..PatternVariableOptions::default()
    };
    verin_rewriting::pattern_variable(ctx, name, options).unwrap()
}

pub fn rule(ctx: &Ctx<'_>, pattern: Expr, becomes: Expr) -> Expr {
    verin_rewriting::rule(ctx, pattern, becomes, None).unwrap()
}

pub fn rule_where(ctx: &Ctx<'_>, pattern: Expr, becomes: Expr, condition: Expr) -> Expr {
    verin_rewriting::rule(ctx, pattern, becomes, Some(condition)).unwrap()
}

pub fn rule_set(ctx: &Ctx<'_>, rules: &[Expr]) -> RuleSet {
    RuleSet::from_rules(ctx, rules).unwrap()
}

pub fn library(ctx: &Ctx<'_>, rule: Expr, theorem: &'static str) -> RuleSet {
    RuleSet::new(
        ctx,
        &[RuleEntry {
            rule,
            theorem: Some(RuleTheorem(std::borrow::Cow::Borrowed(theorem))),
        }],
    )
    .unwrap()
}

/// Every match of the single rule `pattern → pattern` against `subject`,
/// as bindings by placeholder number.
pub fn all_matches(ctx: &Ctx<'_>, pattern: Expr, subject: Expr, limit: usize) -> Vec<Vec<Expr>> {
    let set = rule_set(ctx, &[rule(ctx, pattern, pattern)]);
    set.matches(ctx, 0, subject, limit).unwrap()
}

/// Keeps every recorded step.
#[derive(Default)]
pub struct Steps(pub Mutex<Vec<Step>>);

impl Recorder for Steps {
    fn record(&self, step: Step) {
        self.0.lock().unwrap().push(step);
    }
}

/// A seeded generator (splitmix64), so property tests are reproducible.
pub struct Generator {
    state: u64,
}

impl Generator {
    pub fn new(seed: u64) -> Generator {
        Generator { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub fn below(&mut self, bound: u64) -> u64 {
        self.next_u64() % bound
    }
}

/// `values` in canonical order: placeholders are numbered by the rule, not
/// by how the test wrote them, so tests compare bindings as sets.
pub fn sorted(ctx: &Ctx<'_>, mut values: Vec<Expr>) -> Vec<Expr> {
    values.sort_by(|p, q| ctx.compare(*p, *q));
    values
}

//! A small registry with counted test operations, temporary cache folders,
//! and runs on a fake clock.

use std::cell::Cell;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};
use std::time::Duration;

use verin_execution::{CancelToken, Clock, EngineMemory, FakeClock, Limits, Run};
use verin_kernel::*;
use verin_storage::{CacheConfig, DiskCache, WallClock};

thread_local! {
    /// How many times this thread ran a test operation's implementation.
    static COMPUTED: Cell<usize> = const { Cell::new(0) };
}

pub fn computed() -> usize {
    COMPUTED.with(Cell::get)
}

/// Doubles its argument and takes 2 s on the run's (fake) clock.
fn slow_double(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    COMPUTED.with(|count| count.set(count.get() + 1));
    if let Clock::Fake(clock) = ctx.run().clock() {
        clock.advance(Duration::from_secs(2));
    }
    match arguments {
        [Value::Expr(e)] => {
            ctx.record(|| Step {
                operation: ctx.operation("test.plain").unwrap(),
                inputs: vec![Value::Expr(*e)],
                output: Value::Expr(*e),
                rule: None,
                certificate: None,
            });
            Ok(Value::Expr(ctx.add(*e, *e)?))
        }
        _ => Err(Error::new(ErrorKind::Internal, "one expression")),
    }
}

/// Returns its argument at once, without advancing the clock.
fn quick_identity(_ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    COMPUTED.with(|count| count.set(count.get() + 1));
    Ok(arguments[0].clone())
}

/// Makes a fresh symbol whose identity depends on the invocation.
fn fresh(ctx: &Ctx<'_>, _arguments: &[Value]) -> Result<Value, Error> {
    COMPUTED.with(|count| count.set(count.get() + 1));
    Ok(Value::Expr(ctx.fresh_symbol(0, SymbolOptions::default())?))
}

/// Tries an operation that records a step and then fails, and returns its
/// argument.
fn survives_a_failure(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    COMPUTED.with(|count| count.set(count.get() + 1));
    assert!(ctx.call_named("test.recorded_failure", arguments).is_err());
    Ok(arguments[0].clone())
}

fn recorded_failure(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    ctx.call_named("test.plain", arguments)?;
    Err(Error::new(ErrorKind::IntegralNotFound, "no integral found"))
}

/// Always fails.
fn failing(_ctx: &Ctx<'_>, _arguments: &[Value]) -> Result<Value, Error> {
    COMPUTED.with(|count| count.set(count.get() + 1));
    Err(Error::new(ErrorKind::IntegralNotFound, "no integral found"))
}

/// A deterministic multi-step operation: each step costs one fake second.
fn resumable_sum(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [Value::Integer(end)] = arguments else {
        unreachable!()
    };
    let end = end.to_i64().unwrap();
    let (mut first, mut sum) = match ctx.load_checkpoint()? {
        Some(Value::List(state)) => match state.as_slice() {
            [Value::Integer(next), Value::Integer(sum)] => {
                (next.to_i64().unwrap(), sum.to_i64().unwrap())
            }
            _ => unreachable!(),
        },
        _ => (1, 0),
    };
    while first <= end {
        ctx.check()?;
        COMPUTED.with(|count| count.set(count.get() + 1));
        if let Clock::Fake(clock) = ctx.run().clock() {
            clock.advance(Duration::from_secs(1));
        }
        sum += first;
        first += 1;
        ctx.checkpoint(|| {
            Value::List(vec![
                Value::Integer(Integer::from_i64(first)),
                Value::Integer(Integer::from_i64(sum)),
            ])
        });
    }
    ctx.check()?;
    Ok(Value::Integer(Integer::from_i64(sum)))
}

/// The candidate already equals the answer; checking for further improvements
/// costs two fake seconds and may exhaust the scope before settling the result.
fn best_before_stop(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(best)] = arguments else {
        unreachable!()
    };
    if let Clock::Fake(clock) = ctx.run().clock() {
        clock.advance(Duration::from_secs(2));
    }
    if let Err(stop) = ctx.check() {
        if matches!(stop.kind, verin_execution::InterruptKind::TimeLimit { .. }) {
            return ctx
                .incomplete_best("test.best", *best, IncompleteLimit::Time)
                .map(Value::Expr);
        }
        return Err(stop.into());
    }
    Ok(Value::Expr(*best))
}

pub const CACHEABLE: &[&str] = &[
    "test.double",
    "test.quick",
    "test.fresh",
    "test.failing",
    "test.sum",
    "test.best",
    "test.survivor",
];

fn build(extra: Option<&'static str>) -> Registry {
    let mut builder = RegistryBuilder::new();
    verin_core_functions::register(&mut builder).unwrap();
    verin_sets::register(&mut builder).unwrap();
    builder.operation("test.double", slow_double).unwrap();
    builder.operation("test.quick", quick_identity).unwrap();
    builder.operation("test.fresh", fresh).unwrap();
    builder.operation("test.failing", failing).unwrap();
    builder.operation("test.sum", resumable_sum).unwrap();
    builder.operation("test.best", best_before_stop).unwrap();
    register_incomplete_best(&mut builder, "test.best", "Retry with a larger limit.").unwrap();
    builder.operation("test.plain", quick_identity).unwrap();
    builder
        .operation("test.survivor", survives_a_failure)
        .unwrap();
    builder
        .operation("test.recorded_failure", recorded_failure)
        .unwrap();
    let mut declared: Vec<&str> = CACHEABLE.to_vec();
    declared.extend(["test.plain", "test.recorded_failure"]);
    if let Some(name) = extra {
        builder.operation(name, quick_identity).unwrap();
        declared.push(name);
    }
    for name in CACHEABLE {
        builder.cacheable(name);
    }
    builder.finish(&declared).unwrap()
}

pub fn registry() -> Arc<Registry> {
    static REGISTRY: OnceLock<Arc<Registry>> = OnceLock::new();
    REGISTRY.get_or_init(|| Arc::new(build(None))).clone()
}

/// A registry that declares one more operation (another engine build).
pub fn extended_registry() -> Arc<Registry> {
    static REGISTRY: OnceLock<Arc<Registry>> = OnceLock::new();
    REGISTRY
        .get_or_init(|| Arc::new(build(Some("test.extra"))))
        .clone()
}

/// A directory under the system's temporary folder, removed when dropped.
pub struct TemporaryDirectory(PathBuf);

impl TemporaryDirectory {
    pub fn new() -> TemporaryDirectory {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let path = std::env::temp_dir().join(format!(
            "verin-storage-test-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&path).unwrap();
        TemporaryDirectory(path)
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TemporaryDirectory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// A test configuration: no minimum work, a fixed source stamp, and a
/// fake date.
pub fn config(directory: &Path, clock: &Arc<FakeClock>) -> CacheConfig {
    CacheConfig {
        minimum_work: Duration::ZERO,
        clock: WallClock::Fake(clock.clone()),
        source_stamp: Some("test build".into()),
        ..CacheConfig::in_directory(directory)
    }
}

/// A fresh cache in `directory`.
pub fn cache(directory: &Path, clock: &Arc<FakeClock>) -> Arc<DiskCache> {
    DiskCache::new(config(directory, clock))
}

/// A workspace of `registry` with `cache` attached.
pub fn workspace_with(registry: Arc<Registry>, cache: &Arc<DiskCache>) -> Workspace {
    let workspace = Workspace::new(registry);
    assert!(cache.attach(&workspace));
    workspace
}

pub fn fake_run(clock: &Arc<FakeClock>) -> Run {
    Run::new(
        Limits::default(),
        Clock::Fake(clock.clone()),
        CancelToken::new(),
        EngineMemory::new(),
        1,
    )
}

/// Runs `body` in `workspace` with default settings on the fake clock.
pub fn run<R>(
    workspace: &Workspace,
    clock: &Arc<FakeClock>,
    body: impl FnOnce(&Ctx<'_>) -> Result<R, Error>,
) -> R {
    workspace
        .run(Arc::new(Settings::default()), &fake_run(clock), body)
        .unwrap()
}

pub fn symbol(ctx: &Ctx<'_>, name: &str) -> Expr {
    ctx.symbol(name, SymbolOptions::default()).unwrap()
}

/// A symbol declared in the standard set `domain`.
pub fn member(ctx: &Ctx<'_>, name: &str, domain: &str) -> Result<Expr, Error> {
    let set = ctx.construct(ctx.registry().function(domain).unwrap(), &[])?;
    ctx.symbol(
        name,
        SymbolOptions {
            domain: Some(set),
            ..SymbolOptions::default()
        },
    )
}

/// Calls `operation` on `argument`, returning the result and how many
/// times an implementation ran.
pub fn call(ctx: &Ctx<'_>, operation: &str, argument: Expr) -> Result<(Value, usize), Error> {
    let before = computed();
    let value = ctx.call_named(operation, &[Value::Expr(argument)])?;
    Ok((value, computed() - before))
}

/// The entry files under a cache folder.
pub fn entry_files(directory: &Path) -> Vec<PathBuf> {
    let mut files = Vec::new();
    let mut pending = vec![directory.to_path_buf()];
    while let Some(next) = pending.pop() {
        for item in std::fs::read_dir(next).unwrap().flatten() {
            let path = item.path();
            if path.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|e| e == "entry") {
                files.push(path);
            }
        }
    }
    files.sort();
    files
}

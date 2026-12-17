//! Instructions per `ctx.call` on each cache path, for an operation that
//! returns its argument (pure dispatch and cache overhead):
//!
//! - not cacheable; cacheable with no cache attached; cacheable with the
//!   cache attached but turned off;
//! - with the cache on: a miss whose result is not written (under the
//!   minimum work), and a hit.
//!
//! Run with `cargo run --release -p cedar-storage --example cache_overhead`.
//! Needs hardware instruction counters (macOS on Apple Silicon). The disk
//! paths make system calls (the process counters may include their kernel
//! instructions), so wall time is printed too.

use std::hint::black_box;
use std::sync::Arc;
use std::time::{Duration, Instant};

use cedar_execution::Run;
use cedar_kernel::*;
use cedar_storage::{CacheConfig, DiskCache};
use cedar_test_counters::process_counters;

const CALLS: u64 = 2_000;
const ROUNDS: usize = 9;

fn identity(_ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    Ok(arguments[0].clone())
}

fn registry() -> Arc<Registry> {
    let mut builder = RegistryBuilder::new();
    cedar_core_functions::register(&mut builder).unwrap();
    builder.operation("bench.plain", identity).unwrap();
    builder.operation("bench.cacheable", identity).unwrap();
    builder.cacheable("bench.cacheable");
    Arc::new(builder.finish(&["bench.plain", "bench.cacheable"]).unwrap())
}

/// Median instructions and nanoseconds per call over rounds.
fn measure(mut body: impl FnMut()) -> (f64, f64) {
    for _ in 0..CALLS / 10 {
        body();
    }
    let mut samples: Vec<(f64, f64)> = (0..ROUNDS)
        .map(|_| {
            let start = process_counters().instructions.unwrap();
            let clock = Instant::now();
            for _ in 0..CALLS {
                body();
            }
            let nanoseconds = clock.elapsed().as_nanos() as f64 / CALLS as f64;
            let instructions = process_counters().instructions.unwrap() - start;
            (instructions as f64 / CALLS as f64, nanoseconds)
        })
        .collect();
    samples.sort_by(|a, b| a.0.total_cmp(&b.0));
    samples[ROUNDS / 2]
}

fn row(name: &str, workspace: &Workspace, operation: &str) {
    let run = Run::unlimited();
    workspace.run(Arc::new(Settings::default()), &run, |ctx| {
        let x = ctx.symbol("x", SymbolOptions::default()).unwrap();
        let id = ctx.operation(operation).unwrap();
        let arguments = [Value::Expr(x)];
        let (instructions, nanoseconds) = measure(|| {
            black_box(ctx.call(id, black_box(&arguments)).unwrap());
        });
        println!("{instructions:>10.1} {nanoseconds:>10.0} ns  {name}");
    });
}

fn main() {
    let registry = registry();
    let folder = std::env::temp_dir().join(format!("cedar-cache-overhead-{}", std::process::id()));
    let config = |minimum_work| CacheConfig {
        minimum_work,
        source_stamp: Some("measurement".into()),
        ..CacheConfig::in_directory(&folder)
    };
    println!("instructions per call (median of {ROUNDS} rounds of {CALLS}), wall time");
    let plain = Workspace::new(registry.clone());
    row("not cacheable", &plain, "bench.plain");
    row("cacheable, no cache attached", &plain, "bench.cacheable");

    let off = DiskCache::new(config(Duration::ZERO));
    off.set_enabled(false);
    let workspace = Workspace::new(registry.clone());
    off.attach(&workspace);
    row(
        "cacheable, cache attached and off",
        &workspace,
        "bench.cacheable",
    );

    let missing = DiskCache::new(config(Duration::from_secs(3600)));
    let workspace = Workspace::new(registry.clone());
    missing.attach(&workspace);
    row("cache on: miss, not written", &workspace, "bench.cacheable");

    let hitting = DiskCache::new(config(Duration::ZERO));
    let workspace = Workspace::new(registry.clone());
    hitting.attach(&workspace);
    row("cache on: hit", &workspace, "bench.cacheable");
    let _ = std::fs::remove_dir_all(&folder);
}

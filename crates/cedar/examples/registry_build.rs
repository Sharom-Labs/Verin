//! Instructions and allocations of building the registry, per area and per
//! phase (each area's `register`, marking cacheable operations, `finish`),
//! plus the first workspace and the first expression after it.
//!
//! Run with `cargo run --release -p cedar --example registry_build` (or
//! without `--release` for the cost the debug-built test runner sees). Needs
//! hardware instruction counters (macOS on Apple Silicon). Prints the median
//! of several builds; the area list mirrors `cedar::build_registry`.

use std::hint::black_box;
use std::sync::Arc;

use cedar::*;
use cedar_test_counters::{CountingAllocator, process_counters, thread_allocations};

#[global_allocator]
static ALLOCATOR: CountingAllocator = CountingAllocator;

const ROUNDS: usize = 21;

type Registration = fn(&mut RegistryBuilder) -> Result<(), RegistrationError>;

const AREAS: &[(&str, Registration)] = &[
    ("core-functions", cedar_core_functions::register),
    ("elementary-functions", cedar_elementary_functions::register),
    ("sets", cedar_sets::register),
    ("conditions", cedar_conditions::register),
    ("algebra", cedar_algebra::register),
    ("linear-algebra", cedar_linear_algebra::register),
    ("calculus", cedar_calculus::register),
    ("rewriting", cedar_rewriting::register),
    ("simplification", cedar_simplification::register),
    ("printing", cedar_printing::register),
    ("parsing", cedar_parsing::register),
    ("checking", cedar_checking::register),
];

#[derive(Clone, Copy, Default)]
struct Cost {
    instructions: u64,
    allocations: u64,
    bytes: u64,
}

fn sample() -> (u64, u64, u64) {
    let instructions = process_counters()
        .instructions
        .expect("hardware instruction counters are not readable on this platform");
    let allocations = thread_allocations();
    (
        instructions,
        allocations.allocations,
        allocations.allocated_bytes,
    )
}

fn measure<T>(body: impl FnOnce() -> T) -> (T, Cost) {
    let before = sample();
    let value = body();
    let after = sample();
    let cost = Cost {
        instructions: after.0 - before.0,
        allocations: after.1 - before.1,
        bytes: after.2 - before.2,
    };
    (value, cost)
}

/// One full build, phase by phase; the last row is the whole build.
fn build_once() -> Vec<(String, Cost)> {
    let mut rows = Vec::new();
    let (registry, total) = measure(|| {
        let mut builder = RegistryBuilder::new();
        for (name, register) in AREAS {
            let (result, cost) = measure(|| register(&mut builder));
            result.unwrap();
            rows.push((name.to_string(), cost));
        }
        let (declared, cost) = measure(|| {
            let cacheable = cedar::cacheable_operations();
            let declared = cedar::declared_operations();
            (cacheable, declared)
        });
        rows.push(("declaration lists".to_string(), cost));
        let (cacheable, declared) = declared;
        let ((), cost) = measure(|| {
            for operation in cacheable {
                builder.cacheable(operation);
            }
        });
        rows.push(("cacheable".to_string(), cost));
        let (registry, cost) = measure(|| builder.finish(&declared).unwrap());
        rows.push(("finish".to_string(), cost));
        registry
    });
    let (_, cost) = measure(|| drop(black_box(registry)));
    rows.push(("drop".to_string(), cost));
    rows.push(("whole build".to_string(), total));
    let (_, cost) = measure(|| black_box(cedar::build_registry().unwrap()));
    rows.push(("cedar::build_registry".to_string(), cost));
    rows
}

fn median(values: &mut [u64]) -> u64 {
    values.sort_unstable();
    values[values.len() / 2]
}

fn main() {
    let argument = std::env::args().nth(1);
    // `registry_build start` only computes a first expression, then prints
    // the process's instructions so far: process start to first answer.
    if argument.as_deref() == Some("start") {
        let workspace = Workspace::new(cedar::registry());
        let run = Run::unlimited();
        workspace
            .run(Arc::new(Settings::default()), &run, |ctx| {
                let x = ctx.symbol("x", SymbolOptions::default())?;
                let two = ctx.integer(Integer::from_i64(2))?;
                ctx.add(x, two)
            })
            .unwrap();
        println!("{}", sample().0);
        return;
    }
    // `registry_build N` only builds the registry N times, for a profiler.
    if let Some(count) = argument {
        for _ in 0..count.parse::<usize>().expect("a build count") {
            black_box(cedar::build_registry().unwrap());
        }
        return;
    }
    // The first build in the process is cold (code and data pages touched
    // for the first time); later builds are warm.
    let cold = build_once();
    let (registry, first_registry) = measure(cedar::registry);
    let (workspace, first_workspace) = measure(|| Workspace::new(registry.clone()));
    let run = Run::unlimited();
    let (_, first_expression) = measure(|| {
        workspace
            .run(Arc::new(Settings::default()), &run, |ctx| {
                let x = ctx.symbol("x", SymbolOptions::default())?;
                let two = ctx.integer(Integer::from_i64(2))?;
                ctx.add(x, two)
            })
            .unwrap()
    });
    let process = sample().0;
    let mut samples: Vec<Vec<(String, Cost)>> = Vec::new();
    for _ in 0..ROUNDS {
        samples.push(build_once());
    }
    println!(
        "first build (cold), then the median of {ROUNDS} warm builds; counting allocator installed"
    );
    println!(
        "{:<24} {:>12} {:>12} {:>8} {:>10}",
        "phase", "cold", "warm", "allocs", "bytes"
    );
    for (index, (name, _)) in samples[0].iter().enumerate() {
        let column = |field: fn(&Cost) -> u64| {
            let mut values: Vec<u64> = samples.iter().map(|row| field(&row[index].1)).collect();
            median(&mut values)
        };
        println!(
            "{:<24} {:>12} {:>12} {:>8} {:>10}",
            name,
            cold[index].1.instructions,
            column(|c| c.instructions),
            column(|c| c.allocations),
            column(|c| c.bytes)
        );
    }
    println!();
    println!("after the cold build (single sample)");
    for (name, cost) in [
        ("cedar::registry()", first_registry),
        ("Workspace::new", first_workspace),
        ("first expression (x + 2)", first_expression),
    ] {
        println!(
            "{:<24} {:>12} {:>8} {:>10}",
            name, cost.instructions, cost.allocations, cost.bytes
        );
    }
    println!("process start to first expression: {process} instructions");
}

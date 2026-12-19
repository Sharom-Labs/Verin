//! Instructions and allocations of building the registry, per area and per
//! phase (each area's `register`, marking cacheable operations, `finish`),
//! plus the first workspace and the first expression after it; the marginal
//! cost of one more function or operation; and lookups by name.
//!
//! Run with `cargo run --release -p verin --example registry_build` (or
//! without `--release` for the cost the debug-built test runner sees). Needs
//! hardware instruction counters (macOS on Apple Silicon). Prints the median
//! of several builds; the area list mirrors `verin::build_registry`.

use std::hint::black_box;
use std::sync::Arc;

use verin::*;
use verin_test_counters::{CountingAllocator, process_counters, thread_allocations};

#[global_allocator]
static ALLOCATOR: CountingAllocator = CountingAllocator;

const ROUNDS: usize = 21;

type Registration = fn(&mut RegistryBuilder) -> Result<(), RegistrationError>;

const AREAS: &[(&str, Registration)] = &[
    ("core-functions", verin_core_functions::register),
    ("elementary-functions", verin_elementary_functions::register),
    ("sets", verin_sets::register),
    ("conditions", verin_conditions::register),
    ("algebra", verin_algebra::register),
    ("linear-algebra", verin_linear_algebra::register),
    ("calculus", verin_calculus::register),
    ("rewriting", verin_rewriting::register),
    ("simplification", verin_simplification::register),
    ("printing", verin_printing::register),
    ("parsing", verin_parsing::register),
    ("checking", verin_checking::register),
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
            let cacheable = verin::cacheable_operations();
            let declared = verin::declared_operations();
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
    let (_, cost) = measure(|| black_box(verin::build_registry().unwrap()));
    rows.push(("verin::build_registry".to_string(), cost));
    rows
}

/// Extra functions and operations registered on top of the full registry.
const EXTRA: usize = 1024;

/// Instructions per extra function, per extra operation (registration and
/// `finish`), median over rounds; names are made outside the measurement.
fn marginal_costs() -> (u64, u64, u64) {
    let names: Vec<String> = (0..EXTRA).map(|index| format!("extra_{index}")).collect();
    let declared = verin::declared_operations();
    let mut with_extra = declared.clone();
    with_extra.extend(names.iter().map(String::as_str));
    let mut rows = Vec::new();
    for _ in 0..ROUNDS {
        let mut builder = RegistryBuilder::new();
        for (_, register) in AREAS {
            register(&mut builder).unwrap();
        }
        let descriptors: Vec<FunctionDescriptor> = names
            .iter()
            .map(|name| FunctionDescriptor {
                name: name.clone(),
                decorations: Decorations::default(),
                arity: Some(1),
                properties: FunctionProperties::default(),
                construct: None,
                facts: None,
            })
            .collect();
        let (_, functions) = measure(|| {
            for descriptor in descriptors {
                builder.function(descriptor).unwrap();
            }
        });
        let mut plain = RegistryBuilder::new();
        for (_, register) in AREAS {
            register(&mut plain).unwrap();
        }
        let (_, operations) = measure(|| {
            for name in &names {
                builder.operation(name, |_, _| Ok(Value::Nothing)).unwrap();
            }
        });
        let (registry, extra_finish) = measure(|| builder.finish(&with_extra).unwrap());
        drop(registry);
        let (registry, plain_finish) = measure(|| plain.finish(&declared).unwrap());
        drop(registry);
        rows.push((
            functions.instructions / EXTRA as u64,
            operations.instructions / EXTRA as u64,
            extra_finish
                .instructions
                .saturating_sub(plain_finish.instructions)
                / EXTRA as u64,
        ));
    }
    let column = |field: fn(&(u64, u64, u64)) -> u64| {
        let mut values: Vec<u64> = rows.iter().map(field).collect();
        median(&mut values)
    };
    (column(|r| r.0), column(|r| r.1), column(|r| r.2))
}

/// Instructions per lookup by name of a few functions and of every
/// operation, median over rounds.
fn lookup_costs(registry: &Registry) -> (f64, f64) {
    // Names looked up at runtime (some absent, as printing's check for `I`).
    let functions = [
        "add",
        "power",
        "sin",
        "log",
        "pi",
        "I",
        "matrix",
        "Reals",
        "arctan_xy",
        "re",
    ];
    let operations = verin::declared_operations();
    const REPEATS: usize = 200;
    let mut function_rows = Vec::new();
    let mut operation_rows = Vec::new();
    for _ in 0..ROUNDS {
        let (_, cost) = measure(|| {
            for _ in 0..REPEATS {
                for name in &functions {
                    black_box(registry.function(black_box(name)));
                }
            }
        });
        function_rows.push(cost.instructions);
        let (_, cost) = measure(|| {
            for _ in 0..REPEATS {
                for name in &operations {
                    black_box(registry.operation(black_box(name)));
                }
            }
        });
        operation_rows.push(cost.instructions);
    }
    (
        median(&mut function_rows) as f64 / (REPEATS * functions.len()) as f64,
        median(&mut operation_rows) as f64 / (REPEATS * operations.len()) as f64,
    )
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
        let workspace = Workspace::new(verin::registry());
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
            black_box(verin::build_registry().unwrap());
        }
        return;
    }
    // The first build in the process is cold (code and data pages touched
    // for the first time); later builds are warm.
    let cold = build_once();
    let (registry, first_registry) = measure(verin::registry);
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
        ("verin::registry()", first_registry),
        ("Workspace::new", first_workspace),
        ("first expression (x + 2)", first_expression),
    ] {
        println!(
            "{:<24} {:>12} {:>8} {:>10}",
            name, cost.instructions, cost.allocations, cost.bytes
        );
    }
    println!("process start to first expression: {process} instructions");
    println!();
    let (function, operation, finish) = marginal_costs();
    println!(
        "marginal instructions: {function} per function, {operation} per operation registered, {finish} per operation in finish"
    );
    let (function, operation) = lookup_costs(&registry);
    println!(
        "lookup instructions: {function:.1} per function name, {operation:.1} per operation name"
    );
}

//! Instructions and wall time per enclosure call, through the registry
//! property as the checker calls it, at 64, 128, and 256 bits.
//!
//! Arguments are rationals with full-length mantissas (as the checker's
//! sample points are), rounded to balls at the working precision plus 32.
//!
//! Run with `cargo run --release -p cedar-elementary-functions --example
//! enclosure_cost` (release) or without `--release` (the dev profile that
//! test builds use). Needs hardware instruction counters (macOS on Apple
//! Silicon).

use std::sync::Arc;
use std::time::Instant;

use cedar_arithmetic::{Ball, Integer, Rational};
use cedar_execution::Run;
use cedar_kernel::*;
use cedar_test_counters::process_counters;

const ROUNDS: usize = 5;

thread_local! {
    /// Instructions of the latest measurement's first call (which fills the
    /// constant caches when nothing before needed them).
    static FIRST: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

fn first() -> u64 {
    FIRST.with(|cell| cell.get())
}

fn registry() -> Arc<Registry> {
    let mut builder = RegistryBuilder::new();
    cedar_core_functions::register(&mut builder).unwrap();
    cedar_sets::register(&mut builder).unwrap();
    cedar_elementary_functions::register(&mut builder).unwrap();
    Arc::new(
        builder
            .finish(cedar_elementary_functions::OPERATIONS)
            .unwrap(),
    )
}

fn ball(numerator: i64, denominator: i64, precision: u64) -> Ball {
    let run = Run::unlimited();
    let value = Rational::new(
        Integer::from_i64(numerator),
        Integer::from_i64(denominator),
        &run,
    )
    .unwrap();
    Ball::from_rational(&value, precision + 32, &run).unwrap()
}

fn encode(real: &Ball, imaginary: &Ball) -> Value {
    let mut parts = Vec::new();
    for ball in [real, imaginary] {
        for dyadic in [ball.midpoint(), ball.radius()] {
            parts.push(Value::Integer(dyadic.mantissa().clone()));
            parts.push(Value::Integer(Integer::from_i64(dyadic.exponent())));
        }
    }
    Value::List(parts)
}

/// Median instructions and microseconds per call over rounds.
fn measure(calls: u64, mut body: impl FnMut()) -> (f64, f64) {
    let start = process_counters().instructions.unwrap_or(0);
    body();
    let first = process_counters().instructions.unwrap_or(0) - start;
    FIRST.with(|cell| cell.set(first));
    let mut samples: Vec<(f64, f64)> = (0..ROUNDS)
        .map(|_| {
            let start = process_counters().instructions.unwrap_or(0);
            let clock = Instant::now();
            for _ in 0..calls {
                body();
            }
            let microseconds = clock.elapsed().as_nanos() as f64 / 1_000.0 / calls as f64;
            let instructions = process_counters().instructions.unwrap_or(0) - start;
            (instructions as f64 / calls as f64, microseconds)
        })
        .collect();
    samples.sort_by(|a, b| a.0.total_cmp(&b.0));
    samples[ROUNDS / 2]
}

/// (label, function, real numerator/denominator, imaginary numerator/denominator).
type Case = (&'static str, &'static str, (i64, i64), (i64, i64));

const CASES: &[Case] = &[
    ("exp(7/3)", "exp", (7, 3), (0, 1)),
    ("exp(-61/3)", "exp", (-61, 3), (0, 1)),
    ("log(7/3)", "log", (7, 3), (0, 1)),
    ("log(1000/3)", "log", (1000, 3), (0, 1)),
    ("sin(7/3)", "sin", (7, 3), (0, 1)),
    ("cos(7/3)", "cos", (7, 3), (0, 1)),
    ("tan(7/3)", "tan", (7, 3), (0, 1)),
    ("sin(301/3)", "sin", (301, 3), (0, 1)),
    ("exp(1/3+2i/3)", "exp", (1, 3), (2, 3)),
    ("sin(1/3+2i/3)", "sin", (1, 3), (2, 3)),
    ("log(-1+i/3)", "log", (-1, 1), (1, 3)),
];

fn main() {
    let workspace = Workspace::new(registry());
    let run = Run::unlimited();
    // `--only <text>`: just the cases whose label contains the text, with
    // ten times the calls (for a profiler).
    let arguments: Vec<String> = std::env::args().collect();
    let only = arguments
        .iter()
        .position(|argument| argument == "--only")
        .and_then(|index| arguments.get(index + 1).cloned());
    let mut calls = if cfg!(debug_assertions) { 20 } else { 200 };
    if only.is_some() {
        calls *= 10;
    }
    let wanted = |label: &str| {
        only.as_ref()
            .is_none_or(|text| label.contains(text.as_str()))
    };
    workspace
        .run(Arc::new(Settings::default()), &run, |ctx| {
            let key = ctx.registry().property_key("enclosure").unwrap();
            let hook = |name: &str| {
                let id = ctx.registry().function(name).unwrap();
                match ctx.property(id, key) {
                    Some(PropertyValue::Native(hook)) => hook,
                    _ => panic!("{name} has no enclosure"),
                }
            };
            println!("| case | bits | instructions | microseconds | first call |");
            println!("|---|---:|---:|---:|---:|");
            for precision in [64u64, 128, 256] {
                let bits = Value::Integer(Integer::from_i64(precision as i64));
                for name in ["pi", "E"] {
                    if !wanted(name) {
                        continue;
                    }
                    let function = hook(name);
                    let arguments = [bits.clone()];
                    let (instructions, microseconds) = measure(calls, || {
                        function(ctx, &arguments).unwrap();
                    });
                    println!(
                        "| {name} | {precision} | {instructions:.0} | {microseconds:.1} | {} |",
                        first()
                    );
                }
                for (label, name, real, imaginary) in CASES {
                    if !wanted(label) {
                        continue;
                    }
                    let function = hook(name);
                    // Two roundings of the same point, alternated, so that no
                    // call reuses the previous one's result (sin and cos keep
                    // the latest box's pair).
                    let both = [precision, precision + 1].map(|rounding| {
                        let argument = encode(
                            &ball(real.0, real.1, rounding),
                            &ball(imaginary.0, imaginary.1, rounding),
                        );
                        [bits.clone(), argument]
                    });
                    let mut turn = 0;
                    let (instructions, microseconds) = measure(calls, || {
                        turn ^= 1;
                        function(ctx, &both[turn]).unwrap();
                    });
                    println!(
                        "| {label} | {precision} | {instructions:.0} | {microseconds:.1} | {} |",
                        first()
                    );
                }
            }
            Ok::<(), Error>(())
        })
        .unwrap();
}

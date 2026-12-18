//! Instructions per call for the three Rust call paths, measured in pairs:
//!
//! - direct construction (`ctx.add(x, y)`), against the same work behind
//!   the dispatch table (`ctx.call` with a cached identifier, and
//!   `ctx.call_named`);
//! - the generated typed API (`ctx.simplify`, which currently returns its
//!   input), against `ctx.call` and `ctx.call_named` for the same operation:
//!   pure dispatch overhead.
//!
//! Run with `cargo run --release -p verin --example call_paths`. Needs
//! hardware instruction counters (macOS on Apple Silicon).

use std::hint::black_box;
use std::sync::Arc;

use verin::*;
use verin_test_counters::process_counters;

const CALLS: u64 = 20_000;
const ROUNDS: usize = 15;

fn add_through_dispatch(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    match arguments {
        [Value::Expr(a), Value::Expr(b)] => Ok(Value::Expr(ctx.add(*a, *b)?)),
        _ => Err(Error::new(ErrorKind::Internal, "two expressions")),
    }
}

/// The process registry plus one operation that adds through dispatch.
fn registry() -> Arc<Registry> {
    let mut builder = RegistryBuilder::new();
    verin_core_functions::register(&mut builder).unwrap();
    verin_simplification::register(&mut builder).unwrap();
    builder
        .operation("bench.add", add_through_dispatch)
        .unwrap();
    Arc::new(
        builder
            .finish(&[verin_simplification::OPERATIONS, &["bench.add"]].concat())
            .unwrap(),
    )
}

fn instructions() -> u64 {
    process_counters()
        .instructions
        .expect("hardware instruction counters are not readable on this platform")
}

/// Median instructions per call over rounds.
fn measure(calls: u64, mut body: impl FnMut()) -> f64 {
    for _ in 0..calls / 10 {
        body();
    }
    let mut samples: Vec<f64> = (0..ROUNDS)
        .map(|_| {
            let start = instructions();
            for _ in 0..calls {
                body();
            }
            (instructions() - start) as f64 / calls as f64
        })
        .collect();
    samples.sort_by(f64::total_cmp);
    samples[ROUNDS / 2]
}

fn main() {
    let workspace = Workspace::new(registry());
    let run = Run::unlimited();
    workspace
        .run(Arc::new(Settings::default()), &run, |ctx| {
            let x = ctx.symbol("x", SymbolOptions::default())?;
            let y = ctx.symbol("y", SymbolOptions::default())?;
            let add = ctx.operation("bench.add").unwrap();
            let simplify = ctx.operation("simplify").unwrap();
            let pair = [Value::Expr(x), Value::Expr(y)];
            let single = [Value::Expr(x)];
            let empty = measure(CALLS, || {
                black_box(());
            });
            // Construction rows: the kernel path every operator takes.
            let minus_one = ctx.integer(Integer::from_i64(-1))?;
            let two = ctx.integer(Integer::from_i64(2))?;
            let three = ctx.integer(Integer::from_i64(3))?;
            let pool: Vec<Expr> = (0..(CALLS as usize) * (ROUNDS + 1) + 1)
                .map(|i| ctx.symbol(&format!("s{i}"), SymbolOptions::default()))
                .collect::<Result<_, _>>()?;
            let terms: Vec<Expr> = pool[..100].to_vec();
            let mut next = 0;
            let construction = [
                ("ctx.add(x, y): fresh", measure(CALLS, || {
                    black_box(ctx.add(pool[next], pool[next + 1]).unwrap());
                    next += 1;
                })),
                ("ctx.add(x, y): interned", measure(CALLS, || {
                    black_box(ctx.add(black_box(x), black_box(y)).unwrap());
                })),
                ("ctx.multiply(x, y): interned", measure(CALLS, || {
                    black_box(ctx.multiply(black_box(x), black_box(y)).unwrap());
                })),
                ("x/x: multiply(x, power(x, -1)), guarded", measure(CALLS, || {
                    let inverse = ctx.power(black_box(x), minus_one).unwrap();
                    black_box(ctx.multiply(black_box(x), inverse).unwrap());
                })),
                ("2x + 3x", measure(CALLS, || {
                    let a = ctx.multiply(two, black_box(x)).unwrap();
                    let b = ctx.multiply(three, black_box(x)).unwrap();
                    black_box(ctx.add(a, b).unwrap());
                })),
                ("content_hash(x)", measure(CALLS, || {
                    black_box(ctx.content_hash(black_box(x)));
                })),
                ("100-term sum, one call: interned", measure(CALLS / 100, || {
                    black_box(ctx.construct_builtin(BuiltinFunction::Add, black_box(&terms)).unwrap());
                })),
                ("100-term sum, folded add: interned", measure(CALLS / 100, || {
                    let mut sum = terms[0];
                    for &term in &terms[1..] {
                        sum = ctx.add(sum, term).unwrap();
                    }
                    black_box(sum);
                })),
            ];
            let rows = [
                ("x + y: ctx.add (direct)", measure(CALLS, || {
                    black_box(ctx.add(black_box(x), black_box(y)).unwrap());
                })),
                ("x + y: ctx.call (cached id)", measure(CALLS, || {
                    black_box(ctx.call(black_box(add), black_box(&pair)).unwrap());
                })),
                ("x + y: ctx.call_named", measure(CALLS, || {
                    black_box(ctx.call_named(black_box("bench.add"), black_box(&pair)).unwrap());
                })),
                ("simplify(x): typed API", measure(CALLS, || {
                    black_box(ctx.simplify(black_box(x), SimplifyOptions::default()).unwrap());
                })),
                ("simplify(x): ctx.call (cached id)", measure(CALLS, || {
                    black_box(ctx.call(black_box(simplify), black_box(&single)).unwrap());
                })),
                ("simplify(x): ctx.call_named", measure(CALLS, || {
                    black_box(ctx.call_named(black_box("simplify"), black_box(&single)).unwrap());
                })),
            ];
            println!("construction: instructions per call (median of {ROUNDS} rounds of {CALLS}; loop overhead {empty:.1} subtracted)");
            for (name, value) in construction {
                println!("  {:>8.1}  {name}", value - empty);
            }
            println!("instructions per call (median of {ROUNDS} rounds of {CALLS}; loop overhead {empty:.1} subtracted)");
            for (name, value) in rows {
                println!("  {:>8.1}  {name}", value - empty);
            }
            Ok::<_, Error>(())
        })
        .unwrap();
}

use cedar::*;
use cedar_test_counters::process_counters;
use std::hint::black_box;
use std::sync::Arc;

fn ins() -> u64 {
    process_counters().instructions.unwrap()
}
fn measure(mut body: impl FnMut()) -> f64 {
    for _ in 0..2000 {
        body();
    }
    let mut v: Vec<f64> = (0..9)
        .map(|_| {
            let s = ins();
            for _ in 0..20000 {
                body();
            }
            (ins() - s) as f64 / 20000.0
        })
        .collect();
    v.sort_by(f64::total_cmp);
    v[4]
}

fn main() {
    let workspace = Workspace::new(cedar::registry());
    let run = Run::unlimited();
    workspace
        .run(Arc::new(Settings::default()), &run, |ctx| {
            let x = ctx.symbol("x", SymbolOptions::default())?;
            let y = ctx.symbol("y", SymbolOptions::default())?;
            let s = ctx.add(x, y)?;
            let empty = measure(|| {
                black_box(());
            });
            let rows: Vec<(&str, f64)> = vec![
                (
                    "view",
                    measure(|| {
                        black_box(ctx.view(black_box(x)).unwrap());
                    }),
                ),
                (
                    "facts",
                    measure(|| {
                        black_box(ctx.facts(black_box(x)).unwrap());
                    }),
                ),
                (
                    "compare x y",
                    measure(|| {
                        black_box(ctx.compare(black_box(x), black_box(y)));
                    }),
                ),
                (
                    "compare s s2",
                    measure(|| {
                        black_box(ctx.compare(black_box(s), black_box(x)));
                    }),
                ),
                (
                    "vec alloc 2",
                    measure(|| {
                        black_box(vec![black_box(x), black_box(y)]);
                    }),
                ),
                (
                    "tuple(x,y) holds",
                    measure(|| {
                        black_box(
                            ctx.construct_builtin(
                                BuiltinFunction::Tuple,
                                &[black_box(x), black_box(y)],
                            )
                            .unwrap(),
                        );
                    }),
                ),
                (
                    "equal(x,y) no rule",
                    measure(|| {
                        black_box(
                            ctx.construct_builtin(
                                BuiltinFunction::Equal,
                                &[black_box(x), black_box(y)],
                            )
                            .unwrap(),
                        );
                    }),
                ),
                (
                    "and(x,y)",
                    measure(|| {
                        black_box(
                            ctx.construct_builtin(
                                BuiltinFunction::And,
                                &[black_box(x), black_box(y)],
                            )
                            .unwrap(),
                        );
                    }),
                ),
                (
                    "add(x,y)",
                    measure(|| {
                        black_box(ctx.add(black_box(x), black_box(y)).unwrap());
                    }),
                ),
                (
                    "guarded(x, [])",
                    measure(|| {
                        black_box(ctx.guarded(black_box(x), &[]).unwrap());
                    }),
                ),
                (
                    "integer 1",
                    measure(|| {
                        black_box(ctx.integer(Integer::ONE).unwrap());
                    }),
                ),
            ];
            for (n, v) in rows {
                println!("{:>8.1} {n}", v - empty);
            }
            Ok::<_, Error>(())
        })
        .unwrap();
}

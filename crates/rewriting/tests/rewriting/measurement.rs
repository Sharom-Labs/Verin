//! Instruction counts for matching one expression against synthetic
//! Rubi-shaped rule sets, with the decision tree and by linear trial. A
//! micro-benchmark of the matcher, not a workload benchmark.
//!
//! `cargo test --release -p cedar-rewriting --test rewriting decision_tree_cost -- --ignored --nocapture --test-threads 1`

use std::sync::Arc;

use cedar_execution::Run;
use cedar_kernel::*;

use crate::support::*;

/// `integrate(x^m. (a. + b. x)^n. u_k(x), x) → k`, one head `u_k` per rule.
fn family(ctx: &Ctx<'_>, count: usize) -> Vec<Expr> {
    let x = placeholder(ctx, "x");
    let (m, n) = (optional(ctx, "m", 1), optional(ctx, "n", 1));
    let (a, b) = (optional(ctx, "a", 0), optional(ctx, "b", 1));
    let linear = add(ctx, &[a, multiply(ctx, &[b, x])]);
    (0..count)
        .map(|k| {
            let integrand = multiply(
                ctx,
                &[
                    power(ctx, x, m),
                    power(ctx, linear, n),
                    call(ctx, &format!("u{k}"), &[x]),
                ],
            );
            rule(
                ctx,
                call(ctx, "integrate", &[integrand, x]),
                int(ctx, k as i64),
            )
        })
        .collect()
}

fn instructions() -> u64 {
    cedar_test_counters::process_counters()
        .instructions
        .unwrap_or(0)
}

#[test]
#[ignore = "slow: measurement"]
fn decision_tree_cost() {
    let registry = build_registry(1000);
    for count in [1usize, 100, 1000] {
        let workspace = Workspace::new(registry.clone());
        let run = Run::unlimited();
        workspace
            .run(Arc::new(Settings::default()), &run, |ctx| {
                let before = instructions();
                let rules = rule_set(ctx, &family(ctx, count));
                let compiled = instructions() - before;
                let t = symbol(ctx, "t");
                let linear = add(ctx, &[int(ctx, 1), multiply(ctx, &[int(ctx, 3), t])]);
                let integrand = multiply(
                    ctx,
                    &[
                        power(ctx, t, int(ctx, 2)),
                        power(ctx, linear, int(ctx, 5)),
                        call(ctx, &format!("u{}", count - 1), &[t]),
                    ],
                );
                let subject = call(ctx, "integrate", &[integrand, t]);
                // Warm up, then median of 7.
                let expected = rules.rewrite_linear(ctx, subject)?;
                assert_eq!(rules.rewrite(ctx, subject)?, expected);
                let measure = |tree: bool| -> Result<u64, Error> {
                    let mut samples = Vec::new();
                    for _ in 0..7 {
                        let before = instructions();
                        let found = if tree {
                            rules.rewrite(ctx, subject)?
                        } else {
                            rules.rewrite_linear(ctx, subject)?
                        };
                        samples.push(instructions() - before);
                        assert_eq!(found, expected);
                    }
                    samples.sort_unstable();
                    Ok(samples[3])
                };
                let (tree, linear) = (measure(true)?, measure(false)?);
                println!(
                    "rules {count:>5}: tree {tree:>12} linear {linear:>12} ratio {:>8.1}x compile {compiled:>12}",
                    linear as f64 / tree as f64
                );
                Ok::<(), Error>(())
            })
            .unwrap();
    }
}

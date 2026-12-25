//! Stack slope guard. Run with both `cargo test` and `cargo test --release`.
#![cfg(any(target_os = "macos", target_os = "linux"))]
mod nesting;

#[test]
#[ignore = "slow: measure a fresh stack for each operation and shape"]
fn recursive_operations_fit_the_stack_with_double_headroom() {
    const N: usize = 512;
    const STACK: usize = verin_execution::ENGINE_STACK;
    const LIMIT: usize = verin_execution::MAX_EXPRESSION_DEPTH as usize;
    for op in ["parse", "rust", "print", "compare", "hash", "free", "substitute", "apply", "differentiate", "expand", "factor", "simplify", "evaluate", "save", "load", "lean"] {
        for shape in ["sum", "product", "power", "function", "lambda", "condition"] {
            // Include setup, fixed frames and page rounding: this is an
            // upper estimate rather than subtracting an unrelated baseline.
            let (result, used) = verin_execution::measure_stack(|| nesting::probe(op, shape, N));
            let edges = if matches!(shape, "sum" | "product") { 2*N } else { N };
            let per_level = used.div_ceil(edges);
            eprintln!("{op} {shape}: {per_level} bytes/edge");
            assert!(per_level * LIMIT * 2 <= STACK, "{op} {shape}: {per_level} bytes/edge");
            if let Err(err) = result {
                assert!(matches!(op, "differentiate" | "factor" | "evaluate" | "lean"), "{op} {shape}: {err}");
            }
        }
    }
}

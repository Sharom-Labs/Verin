//! Instructions per call through the C API against the direct Rust API, for
//! a few small operations (the work is tiny, so the difference is the
//! boundary's cost):
//!
//! - Rust inside one call scope (`ctx.add(x, y)` with `ctx` held), and with
//!   a scope entered per call (`workspace.run(..., |ctx| ctx.add(x, y))`),
//!   which is what each C call does;
//! - the typed C function (`cedar_add`, `cedar_expand`, `cedar_to_text`
//!   with the text freed);
//! - the generic entry point (`cedar_operation_call`), with its argument
//!   and result values made and freed.
//!
//! Run with `cargo run --release -p cedar-c --example call_overhead`. Needs
//! hardware instruction counters (macOS on Apple Silicon). The C functions
//! are called from Rust here; a C caller adds only its own call instruction.

// A measurement calling the exports exactly as a C program does: every
// pointer passed is a live local or a handle this program created.
#![allow(unsafe_code, clippy::undocumented_unsafe_blocks)]

use std::hint::black_box;
use std::sync::Arc;

use cedar::*;
use cedar_c::*;
use cedar_test_counters::process_counters;

const CALLS: u64 = 20_000;
const ROUNDS: usize = 15;

fn instructions() -> u64 {
    process_counters()
        .instructions
        .expect("hardware instruction counters are not readable on this platform")
}

/// Median instructions per call over rounds.
fn measure(mut body: impl FnMut()) -> f64 {
    for _ in 0..CALLS / 10 {
        body();
    }
    let mut samples: Vec<f64> = (0..ROUNDS)
        .map(|_| {
            let start = instructions();
            for _ in 0..CALLS {
                body();
            }
            (instructions() - start) as f64 / CALLS as f64
        })
        .collect();
    samples.sort_by(f64::total_cmp);
    samples[ROUNDS / 2]
}

fn row(name: &str, rust: f64, scoped: f64, typed: f64, generic: Option<f64>) {
    let generic = generic.map_or("-".to_owned(), |value| format!("{value:.0}"));
    println!(
        "{name:<10} {rust:>10.0} {scoped:>14.0} {typed:>10.0} {generic:>10}   C typed - Rust in scope: {:+.0}",
        typed - rust
    );
}

fn main() {
    cedar_use_cache(false);
    let empty = measure(|| black_box(()));
    println!("empty loop body: {empty:.0} instructions per iteration (included below)\n");

    let mut workspace = std::ptr::null_mut();
    let mut ctx = std::ptr::null_mut();
    unsafe {
        assert_eq!(cedar_workspace_new(&mut workspace), OK);
        assert_eq!(cedar_context_new(workspace, &mut ctx), OK);
    }
    let shared: Arc<Workspace> = unsafe { &*workspace }
        .workspace
        .read()
        .unwrap()
        .workspace
        .clone();
    let settings = Arc::new(Settings::default());
    let run = Run::unlimited();
    let parse = |text: &str| {
        shared
            .run(settings.clone(), &run, |ctx| {
                ctx.parse(text, ParseOptions::default())
            })
            .unwrap()
    };
    let x = parse("x");
    let y = parse("y");
    let small = parse("x*(y + 1)");

    println!(
        "{:<10} {:>10} {:>14} {:>10} {:>10}",
        "operation", "Rust", "Rust, scoped", "C typed", "C generic"
    );

    // add
    let rust = shared.run(settings.clone(), &run, |c| {
        measure(|| {
            black_box(c.add(black_box(x), black_box(y)).unwrap());
        })
    });
    let scoped = measure(|| {
        black_box(
            shared
                .run(settings.clone(), &run, |c| {
                    c.add(black_box(x), black_box(y))
                })
                .unwrap(),
        );
    });
    let typed = measure(|| {
        let mut result = 0;
        unsafe {
            cedar_add(
                ctx,
                black_box(x.to_bits()),
                black_box(y.to_bits()),
                &mut result,
            )
        };
        black_box(result);
    });
    row("add", rust, scoped, typed, None);

    // expand
    let rust = shared.run(settings.clone(), &run, |c| {
        measure(|| {
            black_box(
                c.expand(black_box(small), ExpandOptions::default())
                    .unwrap(),
            );
        })
    });
    let scoped = measure(|| {
        black_box(
            shared
                .run(settings.clone(), &run, |c| {
                    c.expand(black_box(small), ExpandOptions::default())
                })
                .unwrap(),
        );
    });
    let typed = measure(|| {
        let mut result = 0;
        unsafe {
            cedar_expand(
                ctx,
                black_box(small.to_bits()),
                std::ptr::null(),
                &mut result,
            )
        };
        black_box(result);
    });
    let generic = measure(|| unsafe {
        let argument = cedar_value_new_expression(small.to_bits());
        let arguments = [argument.cast_const()];
        let mut result = std::ptr::null_mut();
        cedar_operation_call(
            ctx,
            c"expand".as_ptr(),
            6,
            arguments.as_ptr(),
            1,
            &mut result,
        );
        black_box(result);
        cedar_value_free(result);
        cedar_value_free(argument);
    });
    row("expand", rust, scoped, typed, Some(generic));

    // to_text
    let rust = shared.run(settings.clone(), &run, |c| {
        measure(|| {
            black_box(
                c.to_text(black_box(small), ToTextOptions::default())
                    .unwrap(),
            );
        })
    });
    let scoped = measure(|| {
        black_box(
            shared
                .run(settings.clone(), &run, |c| {
                    c.to_text(black_box(small), ToTextOptions::default())
                })
                .unwrap(),
        );
    });
    let typed = measure(|| {
        let mut text = std::ptr::null_mut();
        let mut length = 0;
        unsafe {
            cedar_to_text(
                ctx,
                black_box(small.to_bits()),
                std::ptr::null(),
                &mut text,
                &mut length,
            );
            black_box(length);
            cedar_text_free(text);
        }
    });
    row("to_text", rust, scoped, typed, None);

    unsafe {
        cedar_context_free(ctx);
        cedar_workspace_free(workspace);
    }
}

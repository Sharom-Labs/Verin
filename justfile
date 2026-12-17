# Routine commands. Recipes longer than three lines call a script in just/.

check:
    cargo check --workspace --all-targets

# Options pass through, e.g. `just test -p cedar-kernel` or `--workers 2`.
# Regular tier: each test under 1 ms, judged against this machine's baselines.
test *options:
    cargo run --quiet --package cedar-test-runner -- {{options}}

# Slow tier: tests marked `#[ignore = "slow"]` (or `"slow: why"`).
test-slow *options:
    cargo run --quiet --package cedar-test-runner -- --tier slow {{options}}

# Tests of crates changed since the merge base with `base`, plus dependents.
test-changed base="main" *options:
    cargo run --quiet --package cedar-test-runner -- --changed {{base}} {{options}}

# Real-workload benchmarks (release; instructions, wall time when quiet), judged
# against this machine's baselines and stored symrs/SymPy numbers.
# `--compare COMMIT` runs a paired A/B; `--only TEXT` selects workloads.
bench *options:
    cargo run --release --quiet --package cedar-benchmarks -- {{options}}

# Cedar against Mathematica (needs a Wolfram kernel): `sweeps` (heavy kernels
# at growing sizes), `workloads` (the translated workloads), `report`. Runs at
# background priority and waits for a quiet machine; never part of tests.
bench-mathematica *options:
    uv run just/bench_mathematica.py {{options}}

fmt:
    cargo fmt --all

lint:
    cargo clippy --workspace --all-targets -- -D warnings

# `--merge BRANCH` merges first and stops on any conflict; `--detail` adds the
# per-step table; `--show [N]` prints recent gates and runs nothing.
# The merge gate: every check before landing, in order, timed (docs/landing.md).
gate *options:
    uv run just/gate.py {{options}}

# Write the API and bindings from the declarations (--check: fail if out of date)
generate *arguments:
    cargo run --quiet --package cedar-generate -- {{arguments}}

# Build the Python extension into .venv and run the Python suite (tests/python)
test-python *options:
    uv run just/python.py test {{options}}

# Count instructions per call on each Python call path (release build; macOS)
measure-python:
    uv run just/python.py measure

# Write the known Lean rule theorems and the audit's imports (--check: fail if out of date)
lean-theorems *arguments:
    uv run just/lean_theorems.py {{arguments}}

extract-arithmetic *options:
    uv run just/extract_arithmetic.py {{options}}

extract-polynomials *options:
    uv run just/extract_polynomials.py {{options}}

extract-elementary *options:
    uv run just/extract_elementary.py {{options}}

# Pin the Rubi rules of a local OpenSymbolicRules/Integration clone into
# crates/osr/data (`--check`: fail if they differ). No network.
osr-import clone *options:
    uv run just/osr_import.py {{clone}} {{options}}

# Run OpenSymbolicRules Conformance suites (`<suite>.cases.json` files)
# against Cedar's OSR reference engine.
osr-conformance +cases:
    cargo run --release --quiet --package cedar-osr --bin osr-rules -- conformance {{cases}}

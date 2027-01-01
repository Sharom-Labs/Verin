# Routine commands. Recipes longer than three lines call a script in just/.

# Use Lake's shared local artifacts for tooling, including replay launched by
# Rust tests. Nightly and diagnostics can explicitly opt out.
export LAKE_ARTIFACT_CACHE := env_var_or_default("LAKE_ARTIFACT_CACHE", "true")
export LAKE_CACHE_DIR := env_var_or_default("LAKE_CACHE_DIR", home_directory() / ".cache" / "verin-lake")
export LAKE_RESTORE_ARTIFACTS := env_var_or_default("LAKE_RESTORE_ARTIFACTS", "true")
export LAKE_NO_CACHE := env_var_or_default("LAKE_NO_CACHE", "true")

check:
    cargo check --workspace --all-targets

# Shared wide arithmetic contracts, on portable Rust and on GMP where supported.
test-integer-backends:
    uv run just/test_integer_backends.py

# Options pass through, e.g. `just test -p verin-kernel` or `--workers 2`.
# Regular tier: each test under 1 ms, judged against this machine's baselines.
test *options:
    cargo run --quiet --package verin-test-runner -- {{options}}

# Slow tier: tests marked `#[ignore = "slow"]` (or `"slow: why"`).
test-slow *options:
    cargo run --quiet --package verin-test-runner -- --tier slow {{options}}

# Both tiers with content hashes of six bits, where nearly everything collides:
# only the time may differ.
test-short-hashes *options:
    cargo test --workspace --tests --no-fail-fast --features verin-kernel/short-hashes {{options}} -- --include-ignored

# Tests of crates changed since the merge base with `base`, plus dependents.
test-changed base="main" *options:
    cargo run --quiet --package verin-test-runner -- --changed {{base}} {{options}}

# Real-workload benchmarks (release; instructions, wall time when quiet), judged
# against this machine's baselines and stored symrs/SymPy numbers.
# `--compare COMMIT` runs a paired A/B; `--only TEXT` selects workloads.
bench *options:
    cargo run --release --quiet --package verin-benchmarks -- {{options}}

# Verin against Mathematica: `sweeps`, `workloads`, `validate`, or `report`.
# Uses one local Wolfram kernel; never part of the regular test suite.
bench-mathematica *options:
    uv run just/bench_mathematica.py {{options}}

# Local, restricted snippets; see docs/measurements/mathematica-corpus.md.
mathematica-corpus *options:
    uv run just/mathematica_corpus.py {{options}}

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
    cargo run --quiet --package verin-generate -- {{arguments}}

# Build the Python extension into .venv and run the Python suite (tests/python)
test-python *options:
    uv run just/python.py test {{options}}

# Run one contract against the Rust, C, and Python public interfaces.
test-surfaces *options:
    uv run just/python.py surfaces {{options}}

# Count instructions per call on each Python call path (release build; macOS)
measure-python:
    uv run just/python.py measure

# Compare cold numeric calls using already built Python extensions (macOS)
measure-numeric *options:
    uv run --offline just/measure_numeric.py {{options}}

# Build ordinary and profile-ordered development wheels side by side (macOS)
python-layout output:
    uv run --offline just/python_layout.py {{output}}

# Write the known Lean rule theorems and the audit's imports (--check: fail if out of date)
lean-theorems *arguments:
    uv run just/lean_theorems.py {{arguments}}

extract-arithmetic *options:
    uv run just/extract_arithmetic.py {{options}}

extract-polynomials *options:
    uv run just/extract_polynomials.py {{options}}

extract-elementary *options:
    uv run just/extract_elementary.py {{options}}

extract-lean-translation *options:
    uv run just/extract_lean_translation.py {{options}}

extract-checking *options:
    uv run just/extract_checking.py {{options}}

# Pin certified rules from an OpenSymbolicRules clone. Integration by default;
# use --ruleset trigonometry or --ruleset algebra. For integration from an
# OSR-Lean checkout, pass --export DIR (what `just export` wrote at its clean
# HEAD). --check verifies the pin.
osr-import clone *options:
    uv run just/osr_import.py {{clone}} {{options}}

# Run OpenSymbolicRules Conformance suites (`<suite>.cases.json` files)
# against Verin's OSR reference engine.
osr-conformance +cases:
    cargo run --release --quiet --package verin-osr --bin verin-osr-rules -- conformance {{cases}}

# Release instruction crossover for the dense exact linear algebra kernels.
bench-linear-algebra *sizes:
    cargo run --release --quiet -p verin --example parallel_linear_algebra -- {{sizes}}

# Reclaim disk space after stopping all Lean builds; keeps checkout builds.
prune-lean-cache:
    uv run just/lean_environment.py --prune

# Check local main in the dedicated detached nightly worktree.
nightly:
    uv run --offline just/nightly.py

# Compare a stored SymPy simplification call corpus without importing SymPy.
bench-sympy-simplification *options:
    uv run --offline just/sympy_simplify_replay.py {{options}}

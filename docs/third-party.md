# Third-party material

- The [OSR data notice](../crates/osr/data/NOTICE.md) records the MIT notices
  for the pinned OpenSymbolicRules data and its Rubi antecedents. Each data
  header records the source pin.
- Some benchmark workloads and expected answers are based on the SymPy
  library and test suite. See the [SymPy license and notices](../LICENSES/SymPy.txt).
  Benchmark metadata distinguishes library tests from the separate
  `sympy_benchmarks` repository, which does not state a license. A pointer to
  a non-redistributable source does not grant permission to copy it. The
  large-expression and gait datasets are not bundled; the benchmark
  harness reads them only from a local checkout selected with
  `VERIN_SYMPY_BENCHMARKS`.
- Lean and Mathlib are Apache-2.0 and are not vendored. The
  [Lake manifest](../lean/lake-manifest.json) pins the dependency revisions;
  use the license and notices of each dependency when redistributing it.
- The unit tables use numerical constants and conventions, including the
  IAU 2015 Resolution B3 nominal conversions and the NIST SP 811 unit
  definitions cited in the table headers. The source publications are not
  bundled.

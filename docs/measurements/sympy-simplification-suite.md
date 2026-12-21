# Simplification calls from the SymPy test suite

The fixed Mathematica comparison is a useful regression set, but not a
coverage measure. This sweep starts with calls made by a pinned local SymPy
checkout, including calls from tests outside `sympy/simplify`. It records the
method receiver, positional and keyword arguments, source location, test
case, and returned value (or exception). The recorder and replayer are
separate processes. Replaying existing references does not import SymPy or use
the network.

## Reproduce

Run the capture with the checkout's pytest environment and put that checkout
first on `PYTHONPATH`. The checkout must be trusted local source; capture
executes its tests. The default includes slow markers; use `--markers` to
split ordinary from slow tests. The test suite's missing dependencies, skips,
collection errors, and timeouts are not successful captures. Do not infer
coverage of an unexecuted test from the absence of a recorded call.

```sh
python just/sympy_simplify_capture.py "$SYMPY_CHECKOUT" target/sympy-calls.jsonl
just bench-sympy-simplification target/sympy-calls.jsonl target/sympy-paired.jsonl
```

Build the release `sweep` example first. Both artifacts are append-oriented
JSON Lines. The reference file holds inert expression trees; use gzip for
archiving if desired. Replay refuses to resume with a different reference
file, Verin revision, selection, or set of modes. Each unique translated
challenge has one measured slot per strategy; identical challenges retain a
row for every recorded call. Results and rankings go under `target/`, not in
the regular test suite. `--rank-only` re-ranks existing replay results.

The operation list covers general simplification and specialized
trigonometric, power, radical, logarithmic, combinatorial and rational
transformations. The input to the native benchmark is the pre-call
expression; this is a comparison of broader simplification, not a claim that
Verin provides SymPy's method signatures or must use its requested output
shape. Recorded options and extra arguments stay in the reference. Calls
that cannot be represented in the tested input language remain visible as
untranslated; the driver does not drop them from the coverage denominator.
The direct call-site recorder does not count rewrites performed inside a
simplification library as additional test inputs.

## Reading the ranks

- The limit is 10 seconds per measured invocation, not a total suite limit.
  The native process has an external watchdog; Mathematica has an inner
  `TimeConstrained` and a kernel watchdog. Equality checks are separately
  bounded. Initial one-shot times identify candidates for a repeated paired
  timing check; they are not evidence of a wall-time regression on their own.
- Witnessed wrong values and domain differences come before size and time.
  Independent symbolic equality establishes agreement of values; held
  substitutions can disprove agreement of domains. Neither a missing probe
  binding nor an undecided symbolic check is a pass. Finite samples do not
  prove equality of the domains.
- Form quality is the node count of the **held answer** (with common exact
  literal encodings normalized), not the count after the comparator's
  evaluator rewrites it. Otherwise `2^(-2*x)*4^x` could be credited as a
  one-node answer even when Verin returned the entire product.
- The time rank pairs passes with `Simplify` and search with `FullSimplify`
  only when both results verified and their sizes agree. A faster but
  larger form or an answer that fills a sampled pole is not a timing win.

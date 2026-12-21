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

## First complete capture and replay

The ordinary selection recorded **4,325** direct calls across 42 operation
names (13,293 test bodies passed); the slow selection added **44,452** calls
across 16 operation names (226 bodies passed, 11 failed). Two slow reference
calls reached the 10-second cap. Every recorded call has a row for each
strategy. Both engines could be run for 3,198 ordinary calls and 2,438 slow
calls per strategy; these include calls whose answers could not be verified.
Ordinary and slow replays had 3,452 and 396 distinct translated
challenge/strategy combinations, respectively. The largest unsupported family
by count was the slow `nsimplify` string-input loop: 40,007 calls, mostly
integer or rational strings rather than expression trees. Plain exact
strings now enter replay as literal integers and rationals. The driver
batches these closed values, with individual operation timings, a whole-batch
watchdog, and single-request retries if a batch fails. Startup differs from
the symbolic run, so literal timings are not evidence of a symbolic speedup.
Decimal approximation and arbitrary text are still not translated. The next
largest unsupported family in the initial slow replay was hypergeometric
expressions. Skipped tests and capture failures do not imply coverage of
their calls.

The first quality ranks led with matrix entries, residuals from integration
and mechanics tests, and trigonometric rational expressions. Some shorter
answers cancel a pole; those are not timing wins. The implementations added
bounded reduction of rational numerators by radical relations, exact
contraction of circular and hyperbolic products, and closed surd
rationalization and denesting. A reported unguarded zero led to a separate
fix: factoring a zero polynomial must retain the domain of its eliminated
logarithms. An audit now also checks for poles of partial calls before
releasing a held answer (for example, Wolfram evaluation of `1/Cot[0]`
can produce zero), and a probe set with no admissible points is inconclusive.

The largest first-run equal-size clock loss was a closed nested radical:
search took 2.868 s, versus about 0.104 s for Mathematica, to find
`10 + 6 sqrt(3)`. After contracting roots of proportional positive
binomials and bounding distribution inside the remaining root, both Verin
strategies produce that same result without a search being needed. The
independent check squares the proposed nonnegative answer and compares it
with the original radicand over the exact radical relations.

## Rechecked gains and gaps

The literal replay produced 80,014 rows for 40,007 calls. Both engines and
the stored reference agreed exactly on all **40,003** representable inputs
in both modes; the four remaining strings were explicitly untranslated.
Including those records, the ordinary and slow ranks account for **97,554**
call/strategy rows. Reference exceptions, timeouts, unsupported input and
inconclusive equality remain separate from checked answers. These totals
are for the recorded local suite, not for tests that were skipped or never
reached a simplification call.

- The largest ordinary form gap was a closed matrix expression, with a
  458-node excess in search. Reducing closed expressions in a bounded
  multiquadratic field yields the stored matrix: entries `1/3`, `sqrt(2)`,
  `0`, and `1/4` (nine held nodes). Principal roots are selected with exact
  signs, and an inverse with a zero norm is never replaced.
- In the slow capture, several mixed exponential and trigonometric
  integration residuals, up to 292 held nodes, now reduce to one-node zero
  values. The Euler-coordinate proof keeps the inverses' nonzero
  conditions, including the pole at the origin in the guarded regression.
  For the fifth-order pole, checking the transported domain instead of
  factoring its Laurent polynomial reduced the same Verin workload from
  116 ms to 0.14 ms (12 measurements per build). At `x = -2/3`, Mathematica's
  unguarded zero extends the domain, so it is not an eligible timing rival.
  Other rational integration residuals still have large unclosed gaps.
- Three new paired samples confirmed the closed nested-radical result in
  both modes. Search took **1.07 ms** at the median, versus **220 ms** for
  `FullSimplify` on that rerun, with seven held nodes on each side. These
  are local wall measurements; the earlier 2.868 s Verin result was a
  one-shot discovery measurement, not a median.

The audit treats a missing probe binding, undecidable guard, or empty
admissible probe set as inconclusive. It checks closed matrix values using
exact algebraic comparisons entry by entry if symbolic equality times out.
Re-ranking a saved result never retains old timing annotations after an
updated audit disqualifies it.

The original 86-case fixture also retained all 172 checked outputs. Four
sub-millisecond time losses against the stored Mathematica samples were
flagged on the shared machine. In a separate alternating old/new Verin run
on those four pairings, instruction counts changed by less than 1.4% in
either direction, while wall medians moved in both directions. Neither
run establishes a blanket no-wall-loss claim on this revision.

Capture and replay JSONL, ranks, and rechecks are local under
`target/clock-gaps/`; the large machine-generated corpus is not checked in.

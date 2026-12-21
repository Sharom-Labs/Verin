# Simplification gaps against Mathematica 15.0.0

The initial 36 workloads in `benchmarks/mathematica/simplify.json` use
stored SymPy 1.14.0 references; the measurement does not run SymPy.
The release sweep at `b9fe0abc` completed all 72 pairings: passes versus `Simplify`,
and search versus `FullSimplify` (1 second on each search side). Each
pairing alternated sides over three rounds of nine timed samples. Values
were checked against the stored reference, with source-domain probes
substituted before Wolfram evaluation. Sizes are Wolfram `LeafCount`s
of the value; guards are audited separately, not counted as leaves.

All 72 value comparisons passed, with no mismatches at the tested
source-domain points. The initial `lost-domain` results for
`tangent-cosine` and `cotangent-power` were artifacts of Wolfram
simplifying the source *before* substituting its pole. Mathematica
fills those sampled holes; Verin correctly retains the conditions.
The `rational-surd-square` source now has its original rational constant
outside the division, as in the stored reference's source test.

The first method improvements used existing selections. `logs` folds
principal arccosine definitions (26 to 8 leaves for `closed-log-power`);
`trig.matching` contracts tangent squares (11 to 1 leaf for
`secant-minus-tangent`, with the cosine pole preserved; 6 to 4 for
`tangent-square`); and `radicals.denest` checks the positive square in
`rational-surd-square` (31 to 17 leaves). `FullSimplify` produced the
same value sizes on all four. `Simplify` produced 26, 1, 4, and 29 leaves
respectively.

## Second batch: hyperbolic addition and logarithm differences

A repeat with the same settings checked all 72 pairings equal in value.
Both Verin strategies now match both Mathematica value sizes on four more
workloads:

| Workload | Before | After | Mathematica |
|---|---:|---:|---:|
| tanh-addition-residual | 18 | 9 | 9 |
| log-positive-scaling | 9 | 2 | 2 |
| cosh-angle-difference | 13 | 6 | 6 |
| sinh-angle-sum | 11 | 6 | 6 |

The existing `trig` method uses midpoint-and-offset coordinates for hyperbolic
sums and differences, and collects tangent additions in two product terms.
The Euler checker verifies the value and both domain inclusions by exact
polynomial division. It tries low powers before the degree-based witness
bound; this avoids huge intermediate polynomials without weakening the check.
For `tanh-addition-residual`, Verin retains all three cosine-hyperbolic pole
conditions, while Mathematica fills sampled constituent poles. The fixture
states the source conditions explicitly: even held substitution can mask an
undefined subexpression if Wolfram takes its reciprocal during evaluation.
The existing `logs` method combines opposite coefficients across a known
positive real divisor without assuming the other argument is real.

## Third batch: Gamma recurrence, positive surd products, and shifted exponentials

The sweep at `b5a5ef4d` checked all 72 pairings equal in value. Both Verin
strategies reduce `gamma-recurrence` from 9 leaves to 1, retaining the
condition that the argument is not a nonpositive integer. Mathematica's
`FullSimplify` also returns one leaf, but fills the sampled poles at zero
and −1. The new rule keeps the poles even when the argument need not be real.
The positive multiquadratic workload drops from 27 to 21 leaves, matching
both Mathematica strategies. Its radicand has a binomial factor: the rule
pairs positive rational surds in a common ratio, and the checker independently
distributes the proposed factors. It leaves the principal square root intact.

The existing `powers.combine` method can factor shifted exponential sums.
The two forms of the closed benchmark were tied when exponentials counted
as one operation each.

## Fourth batch: fewer exponential evaluations

The default cost now charges two units for an exponential. This lets
simplification replace an exponential evaluation with arithmetic when the
unweighted count ties, without changing the strict-decrease rule. The
existing checked rule reduces `exponential-sum` from 11 to 9 leaves in
both strategies, matching both Mathematica results. Setting the `exp`
weight back to one retains the original form.

The release sweep at `4126d715` checked all 72 pairings equal in value.
These are the only remaining larger answers:

| Workload | Pairing | Verin | Mathematica | Difference |
|---|---|---:|---:|---|
| gamma-factorial | search | 9 | 3 | +6 leaves; Mathematica fills a sampled hole |
| factorial-over-x | search | 6 | 2 | +4 leaves; unrestricted factorial argument |

The exact factorial contractions require a proved natural argument. The two
stored factorial workloads have unrestricted symbols; treating them as
Gamma extensions would change Verin's exact-factorial contract. On declared
naturals the contractions work and retain the pole at zero.

### Remaining wall-time gaps

Only stable, value-checked pairings with no sampled domain difference and no
larger Verin value qualify. These are medians of three alternating rounds of
nine samples, in milliseconds. The clock results rank the checked gaps;
they are not a controlled before/after timing comparison.

| Workload | Search | FullSimplify | Difference | Verin passes |
|---|---:|---:|---:|---:|
| sine-angle-sum | 705.74 | 3.99 | +701.75 | 0.064 |
| sine-angle-difference | 647.86 | 4.36 | +643.50 | 0.074 |
| cosine-angle-sum | 166.69 | 4.13 | +162.56 | 0.058 |
| log-pythagoras | 5.02 | 0.48 | +4.54 | 0.033 |

On all four rows the passes and search answers have the same value size.

## Fifth batch: search work after contraction

On the largest loss, profiling put most of the search time in independent
whole-expression checks of candidates too large to win. Search now checks
whole-expression equality only for potential winners; checked local moves
still supply alternatives, including ones that initially grow the expression.
Each congruence round freezes its alternatives before rebuilding parents. One
rebuilt form per node can still travel immediately through enclosing calls;
other forms do not generate combinations until the next round. After native
angle rules stall, the overlapping external pack gets a fallback round on the
existing graph, not another native scan or a fresh progress window. No rewrite,
checker, or cost weight changed.

Paired release comparison: A is `7316345d` (the baseline binary built at
`4126d715` has identical engine sources); B is `224b7221`. Mathematica 15.0.0
ran `FullSimplify`. Each workload used all six orders of the three arms, with
five samples per arm per order and a two-second search budget. The extra
second keeps the slower baseline from hitting the limit. The table reports
medians in milliseconds and millions of retired instructions.

| Workload | A ms | B ms | Mathematica ms | A M instr. | B M instr. | Mathematica M instr. |
|---|---:|---:|---:|---:|---:|---:|
| sine-angle-sum | 709.616 | 0.390 | 4.097 | 10,470.06 | 5.39 | 47.89 |
| sine-angle-difference | 635.630 | 0.523 | 4.247 | 9,474.88 | 7.29 | 48.60 |
| cosine-angle-sum | 154.800 | 0.338 | 3.972 | 2,491.31 | 4.89 | 45.44 |
| log-pythagoras | 4.916 | 0.279 | 0.494 | 65.63 | 3.66 | 5.08 |

A and B produced the same complete results and conditions on all four
workloads. The follow-up 72-pairing corpus sweep at the original one-second
budget also checked every value against the stored references, with
unchanged result sizes and domain probes. No eligible positive wall-time
gap remained in that sweep.

## Sixth batch: real-source workload growth and guarded reduction

The fixture grew from 36 to 86 workloads: 42 more inputs from the pinned
SymPy 1.14.0 tests and eight from Verin's public simplify suite. Each
addition stores its source test and expected value. These are transcribed
expressions, including tests of specialized simplifiers, not generated
stress cases. The corpus is a scalar comparison set, not a claim of coverage
for every SymPy simplify assertion (such as matrix or noncommutative tests).
Both strategies run the same inputs and audit against the same references.

The baseline at `738c52d4` completed 172 pairings. Its largest answer-size
gaps were the radical-and-angle quotient (577 extra leaves per strategy),
the mixed tangent expression (25), the exponential form of cosine times
tangent (21 in search), the sextic trig quotient (14), and a magnitude
quotient (8). The first four families include cancelled denominators;
Mathematica filled some sampled holes. No Verin counterexample was observed.

The fraction normalizer identifies equal radicands before bringing terms
to a common denominator, eliminates circular squares in one coordinate,
and keeps the poles introduced by expressing tangent as sine over cosine.
It bounds distribution and only submits a compact numerator for cancellation.
On wide inputs it tries this contraction before processing local alternatives;
search can work from the contracted result rather than saturating the much
larger discarded seed. Exact Euler contractions, a sign–magnitude identity,
and cancellation inside magnitude quotients close other quality gaps. The
cubic harmonic rule collects double-angle products before the checker-heavy
alternatives, and the passes skip unneeded alternatives once they attain a
known cost floor (while diagnostics retain the competing proposals).
Without tangent, the fraction normalizer now only examines circular waves
in quotients where a square can be exposed. This keeps all 172 answers and
guards unchanged and avoids extra work on the simple certified tangent ratio
and mixed algebra/trigonometry budget tests.

### Answer quality

Both releases passed the stored-value comparisons and sampled domain checks
on all 172 pairings. For numeric probes, the audit supplies values for both
angles in the mixed tangent input and instantiates opaque functions without
changing the separate symbolic comparison. Each probe must bind every
symbol in the held inputs, answers and conditions; missing bindings stop
comparison with the workload and probe number, even if evaluation would
cancel the symbol. The strict recheck of the saved answers changed no rankings.

| Workload | Passes leaves: before → after | Search leaves: before → after | Simplify / FullSimplify leaves |
|---|---:|---:|---:|
| Radical-and-angle quotient | 594 → 17 | 594 → 17 | 17 / 17 |
| Mixed tangent Pythagoras | 26 → 1 | 26 → 1 | 1 / 1 |
| Exponential cosine times tangent | 23 → 2 | 23 → 2 | 22 / 2 |
| Sextic trig quotient | 15 → 1 | 15 → 1 | 1 / 1 |
| Magnitude quotient | 14 → 6 | 14 → 6 | 6 / 6 |

Positive size gaps went from 22 pairings to seven. The two largest remaining
ones are the double-angle quotient (passes) and factorial/Gamma (search),
where Mathematica fills sampled source holes. The next is the factorial
quotient in search (four extra leaves); the other four gaps are one leaf each.

### Clock

The baseline sweep used three warmed samples per arm. The follow-up at
`71525c39` alternated arm order over three rounds with five warmed samples
per round; both sweeps used one second for each search call. No positive
eligible clock gap remained. Remeasuring all Verin calls after tightening
eligibility gave the same ranking against those stored Mathematica samples.
Clock ranking considers only checked answers at least as small as
Mathematica's, with no sampled domain extension by Mathematica.

The two baseline clock flags and the largest quality change were also
measured with all six orders of baseline, candidate, and Mathematica 15.0.0,
with three warmed samples for each arm per order. A is `738c52d4`; B is
`afc6b2a6`. The table reports medians in milliseconds and millions of
retired instructions. The baseline search on the radical-and-angle quotient
reaches the budget; the timings there compare different-size answers, not
an equal-quality speedup.

| Workload / strategy | A ms | B ms | Mathematica ms | A M instr. | B M instr. | Mathematica M instr. |
|---|---:|---:|---:|---:|---:|---:|
| Double-angle quartic / search | 0.561 | 0.129 | 0.453 | 7.155 | 1.603 | 5.232 |
| Factored cubic / passes | 0.101 | 0.012 | 0.166 | 1.071 | 0.126 | 1.765 |
| Radical-and-angle quotient / passes | 162.464 | 0.897 | 15.595 | 1,907.134 | 10.953 | 213.341 |
| Radical-and-angle quotient / search | 1,000.212 | 0.903 | 19.230 | 17,290.235 | 11.719 | 261.676 |

The factored cubic baseline wall-time loss did not reproduce in the
three-arm measurement, but the candidate still used 8.5× fewer instructions
than the baseline. The quartic clock loss did reproduce and closed, with
4.5× fewer instructions than the baseline.

## Seventh batch: cancellation without filling poles

The passes now reduce `sin(2*x)/(sin(x)*cos(x))` to `2` with two
nonzero conditions. The hyperbolic identity works the same way, including
at complex arguments. With integer powers, a surviving denominator still
excludes its own zeros; only factors removed from the denominator need
explicit guards. The public regression tests check both original poles
and the value at a regular point, including a case with a surviving
reciprocal and the complex zero of `cosh`.

Both strategies can now absorb an exact scalar into a two-term numerator
when both terms already have explicit coefficients. This saves a multiply
for the oscillatory denominator without changing its pole at zero. It is
not a general distribution pass: it does not duplicate a symbolic factor,
and the existing cost check still has to favor the result.

The unrestricted factorial workloads are not rewritten as Gamma: that
would change the exact-factorial domain. The two factored bilinear forms
still tie under the engine's operation count; their one-leaf difference
alone does not justify changing the global cost model.

The release sweep at `38f1e339` reconfirmed 172 complete and stable
answers. It reused the strict audit for identical values and conditions
and checked the three changed answers against Mathematica 15.0.0:

| Workload / strategy | Verin leaves: before → after | Mathematica leaves |
|---|---:|---:|
| Double-angle quotient / passes | 9 → 1 | 1 |
| Oscillatory denominator / passes | 16 → 15 | 15 |
| Oscillatory denominator / search | 16 → 15 | 15 |

Positive size gaps fell from seven to four. No value or Verin domain
failure was observed, and no eligible clock gap appeared against the saved
Mathematica samples. The paired run below separately measured the three
changed results in all six orders of baseline (`afc6b2a6`), candidate
(`38f1e339`), and Mathematica, with three warmed samples per arm per order.
These are medians; the new contractions trade a little more work for
smaller values, not an across-the-board speedup.

| Workload / strategy | Baseline ms | Candidate ms | Mathematica ms | Baseline M instr. | Candidate M instr. | Mathematica M instr. |
|---|---:|---:|---:|---:|---:|---:|
| Double-angle quotient / passes | 0.0177 | 0.0206 | 0.079 | 0.194 | 0.212 | 0.627 |
| Oscillatory denominator / passes | 0.0431 | 0.0525 | 2.688 | 0.491 | 0.671 | 31.428 |
| Oscillatory denominator / search | 0.0645 | 0.0783 | 11.227 | 0.731 | 0.939 | 130.198 |

## Eighth batch: affine content and scaling ladders

In both strategies, the factored bilinear case now takes the common
integer coefficient out of its affine factor, reducing 11 leaves to 10
as in Mathematica. The default simplify measure prefers not repeating
that coefficient when the ordinary operation counts tie. The rewrite
is exact over finite scalars, and four public regression cases require
proved evidence. No domain guard changed.

The fixed corpus sweep reconfirmed all 172 values and conditions; only
the two bilinear pairings changed. The two remaining size gaps are
`factorial(x)/x` (6 versus 2 leaves) and `1 + factorial(x)/gamma(x)`
(9 versus 3). Substitution at `x = 1/2` leaves exact factorial unevaluated,
whereas the Gamma continuations give values. At `x = 0` both original
ratios are undefined. Restricting an unrestricted call to a narrower
domain is not a simplification either. The existing contractions on
proved naturals still retain the zero pole.

Balanced timings used all six orders of baseline (`38f1e339`), candidate
(`e6b4e76e`) and Mathematica 15.0.0, three warmed samples per arm and order.
The fixed-corpus comparison with saved Mathematica samples flagged
log-Pythagoras once; the paired comparison did not reproduce that loss.
Bilinear simplification costs more instructions for the smaller answer.

| Workload / strategy | Baseline ms | Candidate ms | Mathematica ms | Baseline M instr. | Candidate M instr. | Mathematica M instr. |
|---|---:|---:|---:|---:|---:|---:|
| Factored bilinear / passes | 0.0040 | 0.0061 | 0.199 | 0.040 | 0.076 | 1.982 |
| Factored bilinear / search | 0.1114 | 0.1272 | 2.982 | 0.581 | 0.678 | 18.399 |
| Log-Pythagoras / search | 0.2749 | 0.2873 | 0.571 | 3.407 | 3.464 | 5.111 |

### Reproducing the size ladders

The fixed 86-case corpus is unchanged. The following separate run uses
the same executable and records warmed medians, answer sizes and sampled
domain differences for every rung:

```sh
uv run just/mathematica_simplify.py --ladder surd-square \
  --ladder shifted-double-angles --strategy search --budget-ms 4000 \
  --repeats 3 --rounds 1 --output target/simplify-ladders.json
```

Use a release build of the `verin-benchmarks` `sweep` example. `--size`
can be repeated to select specific sizes for one family. Omit `--strategy`
to measure both `Simplify` and `FullSimplify`. The four-second search
budget is on both engines and leaves room to measure the one-second
region without deliberately placing a timeout at one second.

- **Surd square:** the width counts independent square roots of successive
  primes. Square the sum explicitly and take its principal square root;
  the independent reference is the original positive sum. The default
  widths are 2–6. Six is the last measured completed width near one second;
  the pilot warm-up at seven aborted. This ladder exposes answer-size
  differences even at timings far below the search limit.
- **Shifted double angles:** the width counts distinct translates of
  `sin(2*x)/(sin(x)*cos(x))` in a sum over the same variable. The reference
  on the original domain is twice the width, and the probes include sine
  and cosine poles of the first, middle and last translates. A constant
  with missing guards is not a valid Verin answer. The default widths
  are 1, 16, 64, 128, 192, 224 and 256.

All 12 search rungs passed the value and sampled-domain audit. Selected
medians from three warmed calls on Mathematica 15.0.0 and the release
candidate are below. Leaves are input / Verin value / Mathematica value;
the counts do not include Verin's guards.

| Family | Width | Leaves | Verin ms | Mathematica ms |
|---|---:|---:|---:|---:|
| Surd square | 5 | 76 / 76 / 58 | 0.032 | 89.187 |
| Surd square | 6 | 111 / 111 / 104 | 0.268 | 621.286 |
| Shifted double angles | 192 | 2881 / 2881 / 1 | 4000.079 | 661.111 |
| Shifted double angles | 224 | 3361 / 3361 / 1 | 4000.086 | 1010.809 |
| Shifted double angles | 256 | 3841 / 3841 / 1 | 4000.106 | 1513.859 |

At width 224, Mathematica returned `448` and filled sampled poles. Verin
returned an unchanged value at the search budget, keeping the original
poles. The comparison is a scaling baseline with different output sizes
and domains, not an equal-quality speedup claim.

## Ninth batch: rank all 86 workloads by wall-time difference

The comparison now emits two complete rankings, each with 86 workloads,
ordered by warmed median Verin time minus warmed median Mathematica time.
This includes negative deltas and labels sampled domain differences. The
separate clock-gap list is still restricted to equal checked values of no
larger size with no sampled domain difference. A raw timing rank alone
is not evidence that two engines did the same work.

Reproduce both rankings with a release build of `verin-benchmarks`'s
`sweep` example:

```sh
uv run just/mathematica_simplify.py --repeats 3 --rounds 2 \
  --output target/simplify-ranked.json
```

The fresh baseline at `51635240`, with two alternating rounds of three
warmed calls, had no positive deltas. Its closest raw pairings were
`verin-haversine-double-angle` (−0.0027 ms against `Simplify`) and
`zero-over-linear` (−0.0039 ms against `FullSimplify`, which fills the
pole). An earlier single sweep flagged `log-pythagoras` at +0.123 ms,
but this did not reproduce before the fix. A probe for
`cancel-affine-function` now sets `x = -3, y = 1`, where the opaque
function's probe value makes the denominator zero. Both Mathematica
modes fill this hole; Verin still excludes it.

The largest opportunities received three general changes: exact checking
compares a registered elementary head directly with its defining body;
zero rational numerators bypass the polynomial GCD and removed linear
factors bypass factorization, without dropping any zero of the old
denominator; and default search seeds from a compact closed unary
incumbent instead of also rebuilding the discarded symbolic tree. The
last change is a search heuristic, not an equality proof. The
log-Pythagoras test now requires a complete answer within a fixed amount
of additional engine memory (12 KiB).

The paired release comparison used all six orders of baseline
(`51635240`), candidate (`ceae7cf4`), and Mathematica 15.0.0, with three
warmed calls per arm and order. The unchanged haversine leaf is the control:
its instruction count is unchanged. Both guarded rational workloads
retain their original poles, unlike Mathematica.

| Workload / strategy | Baseline ms | Candidate ms | Mathematica ms | Baseline M instr. | Candidate M instr. | Mathematica M instr. |
|---|---:|---:|---:|---:|---:|---:|
| Haversine double angle / passes | 0.01535 | 0.00531 | 0.02100 | 0.173 | 0.051 | 0.135 |
| Haversine leaf / passes | 0.00375 | 0.00479 | 0.01450 | 0.034 | 0.034 | 0.078 |
| Zero over linear / passes | 0.02415 | 0.01617 | 0.03450 | 0.247 | 0.170 | 0.232 |
| Zero over linear / search | 0.03081 | 0.02277 | 0.03250 | 0.324 | 0.238 | 0.238 |
| Affine cancellation / passes | 0.03927 | 0.02879 | 0.05950 | 0.354 | 0.283 | 0.512 |
| Affine cancellation / search | 0.04210 | 0.03435 | 0.05750 | 0.441 | 0.367 | 0.520 |
| Log-Pythagoras / search | 0.26215 | 0.02121 | 0.50750 | 3.452 | 0.218 | 5.062 |

The merged engine (`f0d6e961`) regenerated all 172 values and conditions.
They were identical to the strictly audited baseline; the only positive
size gaps are still the two unrestricted factorials. Its full timing
rankings use 15 warmed Verin samples per row against the six saved
Mathematica samples. The only positive raw delta, +0.0081 ms for
`rational-square-inverse` against `Simplify`, was a different-domain row:
Verin still requires `x + y ≠ 0`. It did not reproduce in a six-order
repeat on the merged engine (0.05373 ms Verin vs 0.14050 ms Mathematica,
0.668 vs 1.109 million instructions). The same repeat confirmed the
log-Pythagoras improvement: 0.27856 → 0.02196 ms against 0.53100 ms, and
3.449 → 0.219 million Verin instructions. No equal-result wall-time loss
was confirmed.

## Tenth batch: timing recheck and shared scaling sweeps

A rerun on the landed engine regenerated all 172 answers and conditions
unchanged. Both 86-case rankings used 15 fresh warmed Verin samples per
row against six saved Mathematica samples. Neither ranking had a positive
wall-time delta. The closest pairings were `verin-haversine-leaf` against
`Simplify` (−0.01125 ms) and guarded `zero-over-linear` against
`FullSimplify` (−0.01513 ms). The previous raw leader,
`rational-square-inverse`, also stayed ahead in four fresh alternating
rounds of three samples per engine: 0.06029 vs 0.12250 ms against
`Simplify`, and 0.17571 vs 0.55800 ms against `FullSimplify`. The two
factorial size gaps and all pole guards remain unchanged. No engine
change was warranted by these timings.

### Shared scaling sweeps

The two ladders are also in the shared sweep registry as
`simplify_surd_square` and `simplify_shifted_double_angles`. They reuse
the same generated expressions and four-second search budgets. On a
checkout with the scaling-pass command, select both with:

```sh
just bench-mathematica scaling-pass --only simplify_ \
  --store target/simplify-scaling.json --prebuilt
```

Use a matching release `sweep` for `--prebuilt`, or specify a pinned
executable and its revision. The shared checker records timings even
when it cannot admit the row to a scaling fit. Admission requires an
audited equal value, no sampled domain difference, and a Verin value no
larger than Mathematica's. This uses the same held probes as the fixed
corpus.

The scaling trial reused the calibrated Mathematica timing of 1.011 s
at shifted-double-angle width 224. It excluded that pair from scaling
fits: Mathematica returns 448 and fills sampled holes; Verin retains the
source's poles. Surd width 6 is off target at 0.621 s, and Verin's value
has 111 leaves versus Mathematica's 104. Only two smaller surd rungs met
the comparison criteria, not enough for a three-point slope.

The [near-second simplification follow-up](2026-12-21-simplify-near-second.md)
adds `Simplify` anchors and repeats the Verin side against the stored
`FullSimplify` calibration after improving the two normal forms.

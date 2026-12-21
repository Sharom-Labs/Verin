# Fixed real simplification workloads

The [registered panel](../../benchmarks/mathematica/real-simplify.json)
contains 130 distinct expression/domain/strategy pairs from 109 captured
suite calls. It includes 107 pairs whose stored Mathematica time was at
least 90 ms and adds the slowest stored Verin/Mathematica ratios in each
family (top ten, with overlaps). The tags cover 27 trigonometric, 82
rational, 74 radical, and 68 log/exp pairs; a pair can have several tags.
The corpus inputs are neither synthetic size ladders nor reproductions of
operation-specific APIs: each side simplifies the same captured scalar.

## Method

Measure the control `efc6b80d` and candidate `15463455` against Mathematica
15.0.0. Pair Verin passes with `Simplify` and search with `FullSimplify`.
The search budget is 9.8 s. Use an untimed warm-up and three timed
operation calls; report wall medians. Parsing, printing and process
startup are not part of the per-operation timings. Use the same symbol
declarations on both sides and reuse the identical Mathematica
observation across native revisions when available. See the [run and
report commands](../design/mathematica-comparison.md#fixed-real-simplification-workloads).

Check the results against the held source, not merely against each
other. Try exact value equality and check source and result definedness
before allowing evaluation to cancel a denominator. Distinguish a
proof of matching domain from a panel of probes that found no change.
Exact points on a pole are counterexamples, not evidence that a
singularity is removable under the input's semantics. A censored or
failed run is not included in the same-domain ratio ranking.

## Coverage and comparisons

Both builds recorded all 130 pairs. The cumulative measurement and audit
charge was 2,772.51 of 3,600 seconds. Counts below distinguish domain
proofs from evidence based on sampling.

| Ranking group | Control | Candidate |
|---|---:|---:|
| Same domain as the source | 25 | 33 |
| No sampled difference; not a domain proof | 46 | 32 |
| Not comparable | 59 | 65 |

Of the 65 candidate rows not ranked, 29 have exact domain counterexamples,
32 are unverified or incomplete, and four lacked an audit reply. The 33
same-domain rows include seven trig, four rational, 29 radical, and six
log/exp pairs (tags overlap). Verin is faster on all 33; its largest
measured Verin/Mathematica ratio in this group is 0.086. This does not
extend to the probe-only group: `877927ca` takes 121.9 vs 5.725 ms, and
its use of an unspecified function prevents this audit from proving
that the original expression is defined everywhere the result is.

## General changes

- For a rational or wave identity, compare domain restrictions as
  unions of zero sets of factored polynomials. Test exact divisibility
  of powers via remainders, rather than expanding a product to a high
  power. Equal restrictions are deduplicated; both inclusions still
  have to be proved, and omitting even one pole fails the check.
- Extract varied low-cost representatives of wide congruence classes.
  Keeping fewer near-equivalent descendants of one shape saves search
  work while preserving a slot for a different form; it does not
  assert optimality.
- For small mixed real affine squares use the rational constant and
  square/cross terms to propose a denesting. Independently square the
  result in a total real fragment. Use a magnitude if the sign of the
  real root is not known; do not apply this to a general complex square.
- For squared linear circular forms, propose the value at sine zero and
  cosine one without expanding the input. Check that the two diagonal
  coefficients agree and the cross coefficient vanishes. The angles
  must agree and be total on the declared domain. This makes sums of
  squared trigonometric components available to the local passes rather
  than requiring search to expand and collect them.

## Largest matched improvements

Times are milliseconds. A cap is a censored observation, not a time to
completion. Use the short call IDs to find the exact source and pairing in
the fixture.

| Captured call (`FullSimplify` pairing) | Mathematica | Verin, control → candidate | Domain evidence |
|---|---:|---:|---|
| Plane norm `dc7e9556` | 1.313 | 65.75 → 0.113 | Same domain; both return 1 |
| Plane norm `5d3bf943` | 3.112 | 102.29 → 0.113 | Same domain; both return 1 |
| Mixed radical square `b42b224c` | 1,215.17 | ≥9,800 → 100.52 | Same closed principal root |
| Exponential quotient `e0f000dd` | 4.858 | ≥9,800 → 5.07 | Mathematica fills a source pole |
| Rational exponential form `69439894` | 5.802 | ≥9,800 → 11.88 | Mathematica fills a source pole |
| Exponential quotient `2773713f` | 4.178 | 4,550.53 → 27.10 | Mathematica fills a source pole |
| Three-angle cotangent `7c34b394` | 119.84 | ≥9,800 → 321.74 | Mathematica fills a source pole |
| Transform with radicals and gamma `d4033798` | 687.77 | 2,449.84 → 8.23 | Mathematica answer not verified against source |

The plane norms were about 50× and 33× slower than Mathematica, and are
now about 12× and 27× faster. The mixed radical call returns the magnitude
of a closed real sum: its source radicand is the square of
`1 + sqrt(1 + sqrt(3)) + cos(2) + cos(3)`. The Mathematica radicand is the
same square, using `cos(1) + cos(5) = 2 cos(2) cos(3)`. Both principal
roots are defined. In contrast, `2773713f` has a zero denominator at
`caseVar0 = pi`, `caseVar1 = 1`; Mathematica returns unconditional zero.
For `7c34b394`, setting the first angle to zero makes the source
undefined even when the cotangent of the sum is finite. The speedups
on these rows do not trade away the source's restrictions and are not
same-domain wins.

## Follow-up: compact results without another Mathematica run

The follow-up reran Verin for the 33 rows admitted by the stored
same-source-domain ranking. It kept the Mathematica answers, times, and
original domain classifications unchanged. All 33 native answers completed,
with stable output and no new guards. No Mathematica kernel was started;
this is not a fresh Mathematica domain audit of the changed expressions.
Fifteen native answers changed. The native same-domain checker proved
seven directly. For six closed expressions it could not prove directly,
exact conversion of the source and answer selected the same indexed
algebraic root. For the two real spherical-wave expressions, independently
compare Laurent coefficients in the two unit exponentials: the shared
positive radical scale is total, and there is no variable denominator.

The original ranking has 17 apparent size losses. Its held-input counts
can differ even for the same structure: for example `1/u` versus
`u^(-1)`, and `(-1)^(1/2)` versus `I`. For the offline comparison, count
both saved answer strings using the same normalized tree: sum and product
heads are variadic, exact rational coefficients and `I` are single leaves,
reciprocals use negative powers, and a square root counts as a power.
Count an indexed root's polynomial and index, not just its head. This
normalizes syntax, without expanding, factoring, or evaluating either
answer. These counts are not the original held-input counts.

By this count, the baseline is larger in 12 rows. The follow-up is larger
in none: 24 ties and nine smaller. Representative rows:

| Pair | Before | After | Stored Mathematica |
|---|---:|---:|---:|
| `8baa9dd6` | 197 | 46 | 46 |
| `48cdea85` | 39 | 12 | 12 |
| `a1e4abc0` | 29 | 12 | 12 |
| `eadb7f35` | 32 | 12 | 20 |
| `1d74aafe` | 120 | 104 | 106 |
| `5c70718e` | 24 | 17 | 17 |
| `311c6766` | 23 | 17 | 17 |

The two wide-denominator surd sums now use a single shared denominator.
Their compact displayed layout ties Mathematica; the previous
per-coefficient layout had fewer normalized leaves because even a wide
rational is counted as one leaf. The rewrite reduces repeated wide
integers in the printed result, not the normalized node count in those two
rows.

No same-domain wall loss was present at the start of this follow-up or
appeared on replay. In seven native repeats, the highest Verin/Mathematica
ratio was 0.22. Compact algebraic root search is not free: `8baa9dd6`
went from about 6 ms to about 443 ms while shrinking from 197 leaves to
46; the stored Mathematica median was 6.71 s. Root compaction uses an
exact annihilator and proves the conjugate index; it does not choose a
root by numerical proximity. Closed square denesting, rational-coordinate
factoring, and circular contraction avoid this cost for the other shapes.

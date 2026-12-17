# Certification

Approved 2026-12-16. Lean certification is part of the first stage: each
operation lands with its Lean certificate whenever one is possible.

## Evidence levels

| Level | Meaning | Whom you trust |
|---|---|---|
| `lean_certified` | Lean's kernel accepted the proof | Lean's kernel only |
| `cedar_proved` | Cedar's independent exact checker confirmed it for all values | Cedar |
| `numerically_checked` | confirmed at sample points with guaranteed error bounds | Cedar; probabilistic |
| `inconclusive`, `unsupported`, `failed` | as named | |

`cedar_proved` is renamed with the project before any release.

## Checkers

Each kind of result has an exact checker that confirms it by a different,
usually much simpler, computation: differentiate an antiderivative, multiply
factors back, substitute solutions, check Bézout cofactors. A bug has to exist
in both the algorithm and the checker to slip through. Where deciding "exactly
zero" is impossible in general, the checker falls back to guaranteed-precision
evaluation, and the level is `numerically_checked`.

- **Fast checks** (a small fraction of the operation's cost) run by default and
  can be turned off. Full checking is opt-in.
- `settings(minimum_evidence=...)` raises `InsufficientEvidence` (carrying the
  result and its evidence) when the level isn't reached.
- `ClaimRefuted` is raised whenever a checker proves an answer wrong. It is an
  internal error: a bug in Cedar.

### As built: sample-point checkers (2026-12-17)

`cedar-checking` checks a claim (`left = right`, possibly under guards or
`implies(given, ...)`) or a recorded construction step at deterministic
sample points: small complex rationals drawn from each symbol's domain and
sign facts (sometimes beyond `2π`, two in three complex values off the real
line), seeded by the claim's content.

- **Exact first.** Each point is evaluated in exact complex rationals
  (`+`, `·`, and powers where the principal power is a complex rational).
- **Boxes where exact stops.** A point that met a call of a function with
  the registry property `"enclosure"` (`exp`, `log`, `sin`, `cos`, `tan`,
  `pi`, `E`, `I`; looked up through the registry, no compile dependency) or
  an irrational power is evaluated again with complex boxes (a real and an
  imaginary ball), only while too few exact points agree. Box arithmetic
  covers `+`, `·`, integer powers, and other powers as `exp(w·log z)`
  through the same hooks (Mathlib's `cpow`, argument in `(-π, π]`; a base
  box containing zero is undecided). Boxes are evaluated at 64 bits, raised
  to 128 and 256 while undecided (a box touching a pole or crossing `log`'s
  cut, or overlapping boxes wider than `2^-(p/2)` relative).
- **Conditions** are decided from boxes only when every point of the box
  agrees: `≠` by disjoint boxes, order by separated real balls (imaginary
  part exactly zero), membership by realness and sign; otherwise unknown and
  the point is skipped.

| At a point | Verdict |
|---|---|
| Exact values equal | holds (exactly) |
| Boxes overlap, difference within `2^-(p/2)` of the larger value (at least 1) | holds approximately |
| Exact values unequal, or boxes disjoint, where the left side is defined | **fails**: `ClaimRefuted` with the point as counterexample |
| Left defined, right `Undefined` (an enclosure raised `Undefined`, a guard decided false) | **fails** |
| Left undefined, or anything not decidable at 256 bits | skipped |

| Claim | Level |
|---|---|
| Structurally trivial (`e = e`) | `cedar_proved` |
| No symbols, decided by one exact evaluation | `cedar_proved` |
| No symbols, decided only by boxes | `numerically_checked`, never `cedar_proved` |
| At least 4 agreeing points (exact or boxes; up to 8 are tried) | `numerically_checked` |
| Fewer | `inconclusive` |
| Any failing point | `ClaimRefuted` (for `replace_matching`, whose user rules need not be true: `inconclusive`) |

Every recorded step of the elementary-function rules checks at
`numerically_checked` or better (slow test
`checkers::rules::every_elementary_rule_step_is_numerically_checked`).
Enclosure calls cost about 5 to 25 µs in test builds (they were about
0.5 ms); box tests within the 1 ms budget are in the regular tier, the rest
(1 to 2 ms, mostly the checker's own box evaluation) in the slow tier.

## Where proofs come from

- **Algorithms with certificates:** each operation's declaration names its
  certificate kind: factors, Bézout cofactors, isolating intervals, sums of
  squares, kernel vectors, linear solutions. Lean checks them with standard
  tactics (`ring`, `linear_combination`, `norm_num`, `nlinarith`).
- **Rewriting:** every built-in rule (construction, simplification, `.assume`
  rewrites, Rubi) has a Lean theorem in Cedar's Lean library, proved against
  Mathlib and checked in tests. A certificate for a rewrite chain cites those
  theorems. Rules without a proof are allowed, but results that use them can't
  reach `lean_certified`, and the unproved rules form a tracked to-do list.
  Rubi builds on OpenSymbolicRules.
- **User rules** are stated by `rule.as_equation()`; proving them is the
  user's choice.

## Recording

- `e.describe()` describes a value as it is now; it doesn't replay history.
- `e.op.lazy(...).describe()` shows how an operation reaches its result: by
  determinism, the same steps the eager call took.
- History and certificates for eager results come from
  `with settings(recording=True) as cfg:`, then `cfg.recording.trace(F)`,
  `.certificate(F)`, and `.certify(F)`; steps support `.check()` and
  `steps.first_refuted()`. These names follow the 2026-12-14 approval.
- Recording never changes an answer, and costs nothing when off. Steps are
  found by search, not counted.
- Results whose certificate comes from the result itself (factorizations,
  antiderivatives, linear solves) certify without a trace.
- Whether recording is on by default is decided by measuring its cost: on by
  default if full step recording costs only a few percent.
  Measured 2026-12-17 (`docs/measurements/2026-12-17-recording-cost.md`): full
  recording cost +15.8% on a construction-heavy workload. After per-thread
  step buffers, borrowed step capture, and keeping the settled-call shortcut
  for calls that cite nothing (`docs/measurements/2026-12-17-speed-round-2.md`):
  +7.7% over recording off on the same build (and 3.5% above what recording
  off cost before the round). The default is still to be decided.

## Running Lean

- Lean and Mathlib are an optional install:
  `lean.install(allow_internet=True)`. Without them, certificates can still be
  produced (`.to_lean()`) and checked elsewhere; asking for `lean_certified`
  raises with install instructions.
- One persistent Lean process per session keeps Mathlib loaded.
- Verdicts are cached, keyed by the certificate's hash and the pinned Lean and
  Mathlib versions.

## The bridge works both ways

- **Cedar to Lean:** certificates are structured data, consumed both by
  generated standalone Lean files and by Lean tactics.
- **Lean to Cedar:** a Lean package provides tactics that read a goal, call
  Cedar's C library in process (no subprocess, no network), and turn the
  certificate into a proof that Lean's kernel checks. A local replacement for
  `polyrith` is a natural first tactic.

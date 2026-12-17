# Simplify

As built on the `simplify` branch, 2026-12-17 (first checkpoint). The
approved parts come from the symrs pages (`simplify-expand.md`, `limits.md`
on budgets, `holes.md`, `methods/simplify-all.md`) and Cedar's decisions
(guards keep lost definedness, partial results live in values, `method=`
says how). Everything marked **proposed** is listed in
[open questions](open-questions.md#simplify-2026-12-17).

## The operation

`simplify(expression, method=None, method_exclude=None, strategy="passes",
budget=None)` (declared in `crates/declarations/src/areas/simplification.rs`;
Rust `ctx.simplify(e, SimplifyOptions { .. })`, C and Python generated).

- `method`: absent (or `"auto"`) selects every built-in method. A family
  name selects its methods, a dotted name one; a list means "all of these";
  order and overlap never matter. An empty list, an unknown name (with a
  "did you mean" suggestion), or an exclusion that leaves nothing raises
  `InvalidArgument`. As approved, except the default's name (`"auto"`, not
  symrs's `"all"`; see open questions).
- `method_exclude`: removes methods after expanding names; exclusion wins.
- `strategy`: `"passes"` (approved) or `"search"` (approved; first version
  only, below).
- `budget`: work units (approved as a number); the `timedelta` and dict
  forms are not built (Cedar's declarations have no duration type yet).
- Plain `simplify` returns only the expression, as approved. The steps and
  "did the budget run out" are in `cedar_simplification::simplify_with_report`
  (Rust), and recording gives the certificate (below). A Python
  `simplify.report()` is not built.

## Methods

The registry is `crates/simplification/src/methods/mod.rs`: one line per
method (name, family, description, function, whether it is heavy). A method
looks at one part and may propose a rewrite with the theorems it cites and
the side conditions the facts proved. Later algorithms plug in by adding a
module and a line.

| Name | Status | What it does | Lean theorems (`Cedar.Rules.`) |
|---|---|---|---|
| `trig.matching` | approved name | `sin² = 1 − cos²` and the reverse (any even power, multiplied out), the same for `sinh`/`cosh`, power reduction `sin², cos² → cos 2u`, `sin·cos → sin(2u)/2` (also hyperbolic), `sin·cos⁻¹ → tan` | `simplifySinSquare`, `simplifyCosSquare`, `simplifySinSquareHalf`, `simplifyCosSquareHalf`, `simplifySinhSquare`, `simplifyCoshSquare`, `simplifySinCos`, `simplifySinhCosh`, `simplifyTan` |
| `powers.combine` | approved name | `exp(a)^m·exp(b)^n → exp(m·a + n·b)` (integers `m`, `n`); `x^a·y^a → (x·y)^a` for nonnegative real `x`, `y` | `simplifyExpAdd`, `simplifyMultiplyPower` |
| `powers.denest` | approved name | `(x^a)^b → x^(a·b)` for positive real `x`, real `a`; `√(x²) → |x|` for real `x` | `simplifyPowerPower`, `simplifySquareRootSquare` |
| `logs` | approved name | `c·log a + c·log b → c·log(a·b)` when every argument but one is a positive real; `exp(Σ cᵢ log xᵢ + r) → Π xᵢ^cᵢ · exp(r)`, with `xᵢ ≠ 0` as a guard unless the facts prove it | `simplifyLogAddPositive`, `simplifyExpLog` |
| `rational` | approved name | rational normalization of a whole arithmetic tree: `cancel` where it divides (holes kept as guards), `factor` for a sum without division | none (ring identities) |
| `terms` | **proposed** | collect terms sharing a factor: `a·x + b·x + c → c + x·(a + b)` | none (ring identity) |

All theorems are in `lean/Cedar/Rules/Simplification.lean`, proved against
Mathlib (the file compiles; it was checked with Lean v4.36.0 and the
project's Mathlib). Not built yet from the approved list: `trig.fu`,
`radicals.*`, `gamma.*`, `bessel`, `kronecker`, `piecewise`, `components`,
`uncommon_trig`, `method_custom=`, `checked=`, `cost=`.

Examples (`crates/simplification/tests/simplification/methods.rs`):

| Input | Result |
|---|---|
| `3·sin(x)² + 3·cos(x)² + y` | `y + 3` |
| `cos(x)² − sin(x)²` | `cos(2·x)` |
| `sin(x)/cos(x)` | `tan(x)` |
| `log(p) + log(y)`, `p` positive | `log(p·y)` |
| `log(x) + log(y)`, complex | unchanged (false at `x = y = −1`) |
| `exp(2·log(x))` | `x²  (x ≠ 0)` |
| `√(t²)`, `t` real / `√(z²)` complex | `|t|` / unchanged |
| `(x² − 1)/(x − 1)` | `x + 1  (x ≠ 1)` |
| `x² + 2x + 1` | `(x + 1)²` |

## Validity and conditions

A rewrite fires only where its conditions are proved from facts (declared
domains, or `.assume`); a missing fact means the part is left alone, never
rewritten with a guessed branch. A rewrite that would define the result at
more points carries the lost definedness as a guard (Cedar's holes:
`x + 1  (x ≠ 1)`), so the result equals the input wherever the input is
defined and is undefined exactly where the input is. The input's own guards
are kept on the result. Conditions are never added to restrict where a
rewrite applies (that would make the result undefined where the input is
defined).

## The size measure

"Simpler" is Cedar's operation count per occurrence (`operation_count`,
see [rewriting](rewriting.md)): a guarded value counts its value only. A
rewrite is kept only when it makes this whole number strictly smaller, so
the passes stop. This is the approved measure minus the haversine weights
(Cedar has no haversine family yet); `cost=` is not built.

## Strategies and the budget

- **Passes** (`engine.rs`): a bottom-up sweep over the expression (each
  distinct part once per sweep); at each part every selected method
  proposes, the smallest proposal strictly smaller than the part wins
  (earlier method on ties), and the part is tried again. Sweeps repeat
  until one no longer shrinks the whole; a sweep that does not shrink the
  whole is discarded with its steps. The result is a fixed point:
  `simplify(simplify(e)) = simplify(e)` (property test).
- **Search** (first version): after the passes, multiply out the whole
  expression (`expand`) and run the passes on that; the smaller of the two
  wins. The approved e-graph search and the portfolio strategy are not
  built.
- **Budget**: one work unit per method tried on one part (heavy methods,
  `rational`, cost one more per 16 operations of the part). The default is
  `1000 + 64 × size`. When it runs out the engine stops trying methods,
  keeps the rewrites made so far (each valid), and returns the smallest
  form; the report says `budget_exhausted`.
- **Determinism**: parts in argument order, methods in registry order,
  fixed tie-breaks, no iteration over handle-keyed tables, no threads. The
  same answer for any `threads`.

## Certification

While recording, `simplify` records its own `rewrite_chain` certificate:
claim `equal(expression, result)`, one payload entry per accepted step
(the rewritten part as function and arguments, its output, the side
conditions, and the indices of the theorems it cites). Replaying the steps
in order from the input (each part replaced by its output, parents rebuilt
by construction) gives the result.

| Level | How |
|---|---|
| `cedar_proved` | both sides read as the same rational function of the same atoms with the same domain (`exact_identity`, now used by the `simplify` operation checker and by the `rewrite_chain` certificate checker): rational normalization and collecting |
| `numerically_checked` | each step and the claim at sample points (trig, exp, log steps for now) |
| `lean_certified` | not yet reached: the Lean term printer refuses `sin`, `cos`, `exp`, `log`, `tan` (see next steps) |

## Workloads

None unblocked yet. Of the three `simplification` items in
`benchmarks/blocked.json`: `test_issue_17141_slow` needs `acos(1+I)`'s
logarithmic form (buildable directly) and a check of what Cedar returns;
`test_sincos_rewrite_sqrt_257` is `rewrite(sqrt)` by Gauss periods (not
simplify); `stackoverflow:q79910194` is pure-Python polynomial arithmetic
(degree 131,072), not CAS work.

## Next steps

1. Lean: print `sin`, `cos`, `exp`, `sinh`, `cosh` (total) and `log`
   (definedness `x ≠ 0`), `tan` (`cos x ≠ 0`) in `crates/checking/src/lean/terms.rs`
   and `statement.rs`; add a step-lemma tactic `simp only [POWERS]; simp only
   [theorems]; ring1`; then test `lean_certified` on the trig and log examples.
2. Exact checking of trig, hyperbolic, and exp steps in Euler coordinates
   (`sin u = (E − E⁻¹)/(2i)`, `E = exp(iu)` atoms, known nonzero), so they
   reach `cedar_proved`.
3. The `test_issue_17141_slow` workload with an independently verified
   expected value, and the symrs comparison.
4. OSR's Trigonometry and Algebra rule sets as search moves (growing rules
   such as `sin(2x) → 2 sin x cos x`), citing `OSR.Trigonometry.*`; the
   `rewrite_chain` checker must then accept `OSR.` citations as external
   (today an unknown citation makes the certificate `failed`).
5. The approved e-graph search with its limits; `cost=`; `method_custom=`.

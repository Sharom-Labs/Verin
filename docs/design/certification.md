# Certification

See the [code-derived trust inventory](trust-inventory.md) for exact evidence by operation and certificate kind, including the remaining trusted adapters.

Approved 2026-12-16. Lean certification is part of the first stage: each
operation lands with its Lean certificate whenever one is possible.

## Evidence levels

| Level | Meaning | Whom you trust |
|---|---|---|
| `lean_certified` | Lean's kernel accepted the proof | Lean's kernel only |
| `verin_proved` | Verin's independent exact checker confirmed it for all values | Verin |
| `numerically_checked` | confirmed at sample points with guaranteed error bounds | Verin; probabilistic |
| `inconclusive`, `unsupported`, `failed` | as named | |

`verin_proved` is renamed with the project before any release.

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
  internal error: a bug in Verin.

### As built: sample-point checkers (2026-12-17)

`verin-checking` checks a claim (`left = right`, possibly under guards or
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
| Structurally trivial (`e = e`) | `verin_proved` |
| No symbols or declared functions, decided by the exact property core | `verin_proved` |
| No symbols, decided only by boxes | `numerically_checked`, never `verin_proved` |
| At least 4 agreeing points (exact or boxes; up to 8 are tried) | `numerically_checked` |
| Fewer | `inconclusive` |
| Any failing point | `ClaimRefuted` (for `replace_matching`, whose user rules need not be true: `inconclusive`) |

For the closed evaluation path of `simplify`, `assume`, `replace_matching`,
claims and steps, only the extracted `eval_property` can grant `verin_proved`.
Lean proves its positive decisions for normalized literal tables and arbitrary
partial atoms. The adapter is trusted to read the right handles, builtin
operations, guards, branches and literals. A root proposal must pass an exact
check. Unsupported expressions are not treated as undefined. A box-decided
guard or branch makes the entire pass numerical, even if the selected value
is an integer. Structural and algebraic shortcuts are separate checks.

Finite limit results are checked against the supplied Gaussian value by the
same core. A zero-radius box does not earn exact evidence. The exact Taylor
seed for sine and cosine at zero is proved; the leading-term and jet algorithms
are not. See [Stage 2b](checker-extraction.md#stage-2b-as-built-exact-evaluation-of-closed-claims)
for the exact contracts and remaining trust. This is not per-claim Lean replay.

For numbers-only matrices, `verin_proved` uses the extracted exact entry
and guard evaluator and the proved matrix core. Inverse and negative powers
are checked by multiplication back to the identity. Linear solve certifies
a solution, not uniqueness. Gauss–Jordan certifies the reduced form, pivots,
rank and square determinant; the other checks use these results for bases,
echelon form, cofactors and the adjugate. Nilpotency uses the dimension-th
power. The adapter is trusted for claim binding, shape checks, entry and
index order, and applying all the required comparisons. See
[Stage 2a](checker-extraction.md#stage-2a-as-built-numbers-only-matrices).
The symbolic characteristic polynomial and sampled or box-dependent
results do not get this proof level.

Every recorded step of the elementary-function rules checks at
`numerically_checked` or better (slow test
`checkers::rules::every_elementary_rule_step_is_numerically_checked`).
Enclosure calls cost about 5 to 25 µs in test builds (they were about
0.5 ms); box tests within the 1 ms budget are in the regular tier, the rest
(1 to 2 ms, mostly the checker's own box evaluation) in the slow tier.

### The library's axiom policy (`Verin/Audit.lean`)

`lake build` in `lean/` runs the audit, which collects the axioms of every
theorem in Verin's Lean library transitively (as `#print axioms` does) and
allows:

- everywhere: `propext`, `Classical.choice`, and `Quot.sound`;
- for theorems in the `Verin.Verified` modules and the extracted elementary model:
  also the arithmetic model's execution externals,
  `verin_execution.run.Run`, `Run.check`, and `core.time.Duration` (the
  extracted definitions mention the interrupt check even on paths that never
  call it);
- for theorems generated in the extracted arithmetic and polynomial models:
  also the Aeneas externals the arithmetic model declares for Rust library
  functions it does not translate (`Display::fmt`, `Hash::hash` instances,
  `MaybeUninit`, `Duration`, `Run`, `Run.check`).

No other axiom may be declared anywhere in `Verin`, and those externals only
in `Verin.Extracted.Arithmetic.Model`. Each must have an inhabited shape (a
type, or a function into Aeneas's `Result`), so they cannot prove `False`.
The claims Lean checks at run time, below, get only the first three.

### Extracted root and algebraic-value checks

The [Stage 6 checker](checker-extraction.md#stage-6-as-built-real-isolation-and-algebraic-values)
can give `verin_proved` without running Lean for complete real isolation,
quotient-certified conversions with a common real singleton, and minimal
polynomials with a proved irreducibility verdict. Complex rectangles still
need the separate replay below. A successful tower reduction alone does
not prove minimality, nor do overlapping enclosures prove equality.

### As built: Lean replay (2026-12-17)

Results of these kinds now reach `lean_certified`: Lean checks a theorem
stating the result's own claim, generated from its certificate
(`verin_checking::lean`), run by `verin-lean`.

| Certificate | Operations | Lean statement | Proof |
|---|---|---|---|
| `expansion`, `factorization` | `expand`, `factor`, `together` | equal partial values: `(L ↔ R) ∧ (L₁ → … → left = right)`, or `left = right` when neither side can be undefined | `ring1`, `field_simp` (nonzero factors by `grind`) |
| `cancellation` | `cancel` | equal values on exactly the same domain, including the original poles | `ring1`, `field_simp` and domain equivalence |
| `rewrite_chain` | `simplify` | equal partial values, with the original guards on each side | prove each step using its citations or algebra, then use the steps to prove the equality |
| `rewrite_chain` | `assume`, `replace_matching` | equal partial values (the input of `assume` is restricted by its condition; `replace_matching` assumes the user rules) | cited rules and algebra (the final claim can be proved without a step lemma) |
| `gcd_cofactors` with a tuple claim | `gcd` | polynomial divisibility and a Bézout identity or greatest divisibility | cofactor identities, disjoint leading terms |
| `groebner_basis` | `groebner_basis` | equal spans, reduced Gröbner basis, presentation | `groebnerBasisCertificate` |
| `polynomial_reduction` | `reduce` | multiply-back and normal remainder | sparse support |
| `ideal_membership` | `is_in_ideal` | membership iff zero remainder, and the actual verdict | `idealMembershipCertificate` |
| `root_isolation` | `root_of`, `all_roots`, `real_roots` | ordered isolated roots and multiplicities | Sturm, winding and polynomial identities |
| `algebraic_value` | `minimal_polynomial`, `to_root` | the result, as a polynomial function, is a primitive integer polynomial with positive leading coefficient whose monic normalization is the minimal polynomial; for conversion, equality of values | `minimalPolynomialCertificate`, `toRootCertificate`, Bézout for the content |
| `solution_set` | `solve` | substitution, including definedness, under exhaustive disjoint cases; completeness (`∀ x, equation x → x = r₁ ∨ …`) where Lean can prove it | β reduction, `ring1`, `field_simp`, `grind`; `linear_combination` for completeness |

- **Exact, no junk values.** Each side's definedness is spelled out: every
  power `b^a` needs `Verin.Rules.PowerDefined b a` (for a number `a < 0`:
  `b ≠ 0`), `log x` needs `x ≠ 0`, `tan x` needs `cos x ≠ 0`, and
  every guard holds. Lean's totalized values at poles never decide a claim.
  Powers are Mathlib's principal `cpow`; the proof rewrites integer
  exponents to monoid powers with Mathlib's unconditional lemmas. Declared
  real symbols and real elementary calls use `ℝ` and are cast into `ℂ`
  when needed. The principal log of a negative or possibly negative real
  argument stays complex. Domain facts come from declarations, not from
  scoped assumptions that would escape the claim being proved.
- **Only for the whole claim (2026-12-17):** Lean's acceptance raises a
  certificate to `lean_certified` only when the theorem implies the whole
  claim. A theorem stated from the payload exists only when the claim is
  the statement the payload proves (the same binding Verin's checker
  requires): an `expansion` claiming `x = x + 1` with the payload
  `[x(x+1), x²+x]` has no theorem. A certificate Verin's checker failed is
  never raised. A theorem that proves only part of the claim (a solution
  set without completeness) raises nothing.
- **Never claimed unless Lean said so:** `lean_certified` only when Lean
  exited 0 on a file holding the theorem, and its `#print axioms` report,
  which must be the only report line for that theorem's name in Lean's
  output, lists only `propext`, `Classical.choice`, and `Quot.sound`. The
  Lean project must be built up to date with its sources (`lake build
  --no-build` succeeds), since Lean loads the compiled files, not the
  sources the cache identity hashes. Claims
  are refused before Lean if they contain `sorry`, `axiom`, `native_decide`,
  options, commands (`#`), anything that prints, or any declaration but the
  one theorem; symbol names that are not
  plain identifiers (or are keywords) become `verin_symbol_N`.
- **Batches:** with the resident checker (below), one request per claim, so a
  neighbour never decides acceptance; claims with the same imports go one
  after another, so the checker imports again only when the header changes.
  Without it, all claims of one call go in one file and one Lean process
  (Lean and Mathlib load in seconds; a claim checks in milliseconds). If
  some fail, the others are checked again alone, so a failing neighbour
  never decides acceptance.
- **Cache:** verdicts in `lean-verdicts-v1/` under the disk cache's folder,
  keyed by the theorem's full text and the Lean project's identity (Lean
  commit, `lean-toolchain`, `lake-manifest.json`, the lakefile, and the
  project's Verin sources: `Verin.lean` and everything under `Verin/`); the
  entry holds the text, and a hit must match it. Only final verdicts are
  stored. The checking path is part of the key: a resident verdict carries
  the checker's path, size, and modification time, so verdicts from one path
  never answer for the other. The Aeneas Lean library is pinned to one commit in
  `lean/lakefile.lean` and `lake-manifest.json`, so it is part of the
  identity; extraction refuses to run unless the Charon and Aeneas on PATH
  are built from that commit and the Charon commit it names
  (`just/toolchain.py`).
- **Freshness cost:** the up-to-date check takes about 3 s on Verin's
  project (mostly Lake reading Mathlib's traces); it runs beside `lake env`
  (about 1.5 s), and once per process while the sources and the build's
  traces are unchanged.
- **When:** `Recording::certify` runs Lean only when the settings'
  `minimum_evidence` is `lean_certified`; otherwise nothing changes (one
  comparison). The Lean project is named by `VERIN_LEAN_PROJECT` (proposed);
  without it, `InsufficientEvidence` with the instructions. The Rust entry
  point for many certificates at once is `lean_certify`
  (`lean_certify_with` takes the Lean check as a function).
- **Measured under contention:** one claim alone, 2.1 s
  cold (13 s when Mathlib's files are not in the OS cache), almost all of
  it Lean and Mathlib loading; ten more in one run, 3.0 s (about 0.1 s per
  claim beyond startup); a repeat from the cache, 0.4 to 0.6 ms per claim,
  Verin's own check included. With replay off, `just bench --compare`
  against main shows no change (geometric mean 1.004, the flagged items
  "same" when rerun).

#### Algebraic replay and its limits

`crates/checking/src/lean/` emits the data; `lean/Verin/Replay/` supplies
proofs used by the generated theorem. These are not extra trusted checks.
The same runner and axiom policy apply. The theorems for `gcd`, Gröbner bases,
rational limits and root isolation state the inputs as Verin's polynomial
reading normalizes them, not as the claimed expressions. The core reading
rules and constant-radical reduction are extracted and proved in
[Stage 3b](checker-extraction.md#stage-3b-as-built-strict-polynomial-reading),
conditional on the polynomial algebra laws. The kernel-to-tree adapter,
polynomial implementation and binding to the replay data are still trusted.
For non-expression results (lists
and booleans), pass the recorded operation step's certificate to
`lean_certify`. A refused translation or rejected theorem cannot upgrade
the original evidence.

- Polynomials live in `MvPolynomial (Fin n) ℚ`. Indeterminates follow the
  payload's variable order (for gcd, the checker's atom enumeration).
  `MvPolynomial.funext` reduces ring identities to evaluations over the
  infinite field ℚ. A Bézout pair or a unit cofactor proves greatest
  divisibility. When neither is available, disjoint leading monomials of
  the cofactors also suffice, e.g. `gcd(x*y,x*z)`. Overlapping heads in
  this last case still need a coprimality witness.
- For rational bases, Lean verifies heads, interreduction, sorted order,
  monicity or primitive integer content, both inclusions, and each
  required S-pair by explicit head cancellations. Even a skipped pair
  needs a proof of disjoint support. Graded reverse lexicographic order
  compares prefix totals from longest to shortest. Small examples include
  `x²−x, xy` (nonzero S-polynomial) and `xy−1, y²−x` (elimination).
  No prime-field replay, missing cofactor rows, zero divisors, empty
  bases, dimension claims, or guarded/non-symbol generators. A trace of
  more than 128 cancellations is refused; large proofs can also exceed
  Lean's ordinary elaboration budget.
- For explicit roots the statement includes the entire splitting identity
  with multiplicities, the order, and one unique-root proposition per box.
  Real intervals use signed Euclidean remainders with quotient, degree
  and endpoint sign proofs. A single square-free all-real factor can also
  have formal indexed root nodes: an increasing list of witnesses fills
  the degree, with the exact multiset of roots, and each listed
  `root(p, j)` is stated as the `j`th witness, so the listed order is part
  of the theorem. For a monic quadratic
  off the real axis each horizontal or vertical edge has linear imaginary
  part `p`, and real part `q` quadratic in the same coordinate. The chain
  `p, q, −p, −r` ends at a nonzero constant. Four variation drops prove
  the rectangle count. Tied projections use the linear pair-sum
  polynomial and `equalRealPartOrder`, for example `(x²+1)(x²+4)`.
  Higher-degree winding chains, nonquadratic pair sums, mixed formal
  conjugates, and edges with vanishing corner imaginary part or final
  remainder need other witnesses.
- Closed values use rationals, `I`, positive real square roots and
  arithmetic. Lean proves the annihilator identity, factorization and
  complementary nonvanishing at the value. It proves irreducibility
  independently by degree one or nonsquare quadratic discriminant, not
  by trusting a lift. Higher degrees still need a modular proof or another
  irreducibility test. For quadratic conversion the rational enclosure is
  only a candidate: Lean proves containment for both expressions and
  excludes the other root throughout the rectangle.
- `solution_set`: a solve result claims the complete solution set, so
  `lean_certified` for `solve` means Lean proved both that every listed
  solution solves the equations (under its case) and that there are no
  others. Completeness is in the theorem for one equation in one complex
  or real unknown that becomes polynomial after clearing denominators, also
  with letters, conditions, and a case distinction. For each case the
  theorem says that no other value solves the equation, that each listed
  value is defined and solves it, and that the cases cover everything and
  don't overlap. Every step is an identity `t^m = Σ cᵢ hᵢ` that Verin finds
  with a Gröbner basis and Lean checks with `linear_combination`: the `hᵢ` are
  the equation, the case's conditions, `s² = d` for each root `s = √d`, and
  `b·b⁻¹ = 1` where Lean has proved `b ≠ 0`. Completeness has
  `t = ∏ (x − rᵢ)`. For a real unknown, `t` also has the quadratic factors
  with a negative discriminant, which `lean/Verin/Replay/RealRoots.lean`
  excludes. Where there is no such proof (an unsolved part, several
  unknowns, infinite families, cube roots), Lean still checks that the
  listed values are solutions. The reason then says that only this is
  proved (`LeanCertification::partly`),
  and the level stays what Verin's checker reached: `verin_proved` at
  most. The [extracted solutions checker](checker-extraction.md#solutions-checkerssolutionsrs-extracted)
  requires set equality too: a Bézout-witnessed square-free count, exact
  distinctness and defined zero residuals for a finite univariate answer.
  All other positive checks mean **solutions verified, completeness
  unchecked** and are capped at `numerically_checked`. Both paths retain
  the original denominators.
  Unknown-domain facts are obligations. Empty-only and unsolved sets, and
  identities needing further algebraic relations or non-arithmetic
  functions, may have no proof.

Other gaps:

- Matrices (`determinant`, `inverse`, `linear_solve`, ...): claims are
  checked at points, and their certificates carry no symbolic identity yet.
- Functions other than `+`, `·`, and powers (`exp`, `log`, `sin`, ...): the
  term printer refuses them; derivatives and antiderivatives with
  transcendental functions stay `numerically_checked` (their Taylor jets
  are not proofs).
- `convert_units`: records no certificate; its claim would need the unit
  catalogue's scales as hypotheses.

## Where proofs come from

- **Algorithms with certificates:** each operation's declaration names its
  certificate kind: factors, Bézout cofactors, isolating intervals, sums of
  squares, kernel vectors, linear solutions. Lean checks them.
- **Direct proofs, not search (approved 2026-12-21):** Verin already knows
  why each claim holds, so the generated proof states that reason: the named
  lemma with its inputs, side conditions included, with steps that recur
  proved once as general lemmas in Verin's Lean library. Lean then checks the
  reason instead of finding it. Search tactics in generated proofs (`simp`,
  `norm_num`, `positivity`, `field_simp`, `fun_prop`, `grind`, `nlinarith`,
  `compute_degree`, and the like) are to be replaced, costliest first. One
  stays only where the direct form is measured to be as fast, or does not
  exist yet; those are listed below. Every claim still goes through kernel
  replay, the axiom audit, and the statement check.
  - **Why:** of a steady resident check, about 90% is elaborating the
    generated proof. Profiled over the 73 accepted claims generated by
    `verin-checking`'s slow Lean tests (2026-12-21, 46 s of elaboration),
    33% is Mathlib tactic code run by Lean's interpreter (`fun_prop` 5.6 s,
    `norm_num` 4.9 s, `nlinarith` 0.8 s, linters 1.3 s), 22% typeclass
    inference, `norm_num` itself 5%, and `simp` 3%. The cost is
    concentrated: five claims are 45% of it. One rational limit spent 5.6 s
    in two `fun_prop` calls, and the root-isolation claims
    (`Verin.Replay.Minimal`, 22 s in all) re-derive the same Sturm chain for
    every root with `compute_degree!`, `norm_num <;> ring1`, and `simp`.
  - **Done:** continuity of the normalized polynomials in rational limits is
    a term built from their terms (`continuous_const.mul (continuous_pow k)`
    summed with `.add`), not `fun_prop`: that claim went from 5.4 s to
    0.15 s.
  - **Kept for now (direct form not written yet):** `norm_num`, `field_simp
    <;> ring1`, `grind`, `simp`, `compute_degree!`, `verin_derivative`, and
    `verin_zeros` (lemma search by `first | apply …`) in the series,
    root-isolation, Gröbner, and rewrite-chain generators.
- **Rewriting:** every built-in rule (construction, simplification, `.assume`
  rewrites, Rubi) has a Lean theorem in Verin's Lean library, proved against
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


### Eager recording in Python

```python
from verin import Symbol, settings

x = Symbol("x")
with settings(recording=True) as cfg:
    factored = (x**2 - 1).factor()
    steps = cfg.recording.trace(factored)
    certificate, level = cfg.recording.certify(factored)

assert steps.first_refuted() is None
```

`cfg.recording.certificate(factored)` reads the same certificate without
checking it. `certify` returns the certificate and the evidence-level name;
it honors the active minimum evidence and uses only existing checkers.
`step.check()` returns an evidence-level name or raises `ClaimRefuted` on a
counterexample. An operation step with no certificate is `unsupported`;
`first_refuted()` returns the first refuted step's index, not the index of an
unsupported or inconclusive check. Trace reading and checks use the active
time and memory limits.

A settings scope that explicitly enables recording starts a new recording.
Nested settings that do not specify recording inherit it; explicitly
disabling it records nothing in that scope. The entered `cfg` retains its
recording after the `with` block. Asking for the certificate of a value no
operation in that recording returned raises an error. This does not prevent
an operation's existing independent checker from certifying its result
without a trace.

## Running Lean

- Lean and Mathlib are an optional install:
  `lean.install(allow_internet=True)`. Without them, certificates can still be
  produced (`.to_lean()`) and checked elsewhere; asking for `lean_certified`
  raises with install instructions.
- One persistent Lean process per session keeps Mathlib loaded.
- **Resident checker (approved 2026-12-21; built 2026-12-21).** When Verin
  checks its own results, it uses Angreal's resident checker,
  `angreal-check`. That process pays the import of Mathlib, and of the rules
  a claim needs, once per set of imports. It then checks attempt after
  attempt against that loaded environment, each from a fresh copy of it, so
  one attempt never leaves declarations behind for the next.
  - **Where:** `crates/lean/src/resident.rs`. The checker is the executable
    named by `ANGREAL_CHECK` (the same variable as OSR's resident
    `check-file`), else `angreal-check` on `PATH`. Without either, claims are
    checked in fresh Lean processes as before. A name that is not a file is
    an error, not a silent fallback.
  - **Lifecycle:** started on the first check, through `one-lean
    --admit-only` when `one-lean` is on `PATH` (it waits for memory and an
    idle core, then runs without holding a build slot). Reused by every
    check in the process, started again after it exits or stops answering,
    stopped after two hours without a request, and stopped when Verin exits
    (its input closes).
  - **Acceptance, at least as strict as a fresh run:** each claim is one
    file holding only that theorem, sent with `expect` naming it and its
    statement (`∀ binders, proposition` under the same `open`s), which the
    checker elaborates without the file and compares by the kernel's
    definitional equality. The checker's `ok` requires no error, the
    kernel's replay of every constant the file added, no new axiom, and only
    `propext`, `Classical.choice`, and `Quot.sound`. Verin then checks the
    answer again: no failures or errors, the theorem listed exactly once, as
    a theorem, and every declaration on the standard axioms. An `ok` that
    contradicts its details is not acceptance.
  - **Not checked is not rejected:** a time limit (900 s a request, the
    import included), a crash, an answer that is not JSON or not for the
    request, or a refusal to check (an imported file rebuilt) leaves the
    claim not checked. It is reported as a rejection beginning "not
    checked", never stored in the cache, and the next claim gets a new
    checker. An error outside the claim's lines (the imports) fails the
    whole check, as with a fresh run.
  - **Must-fail tests** (`crates/lean/tests/lean/resident.rs`): a false
    claim, `decide +native` and `native_decide`, `sorryAx` named directly
    (which the word filter lets through), a new axiom, `sorry`, a weaker
    true statement under the claim's name, a file `def` that changes what the
    statement means, the right statement under another name, and a time
    limit. Forged answers are checked without Lean, and a stand-in checker
    exercises crashes, hangs, garbage, restarts, the idle stop, and the
    separate cache keys.
  - **Measured** (2026-12-21, load 6–7 on the shared 8-core machine, the
    114 distinct claims generated by `verin-checking`'s slow Lean tests,
    under 8 distinct sets of imports): one import costs 1.3–3 s (16 s cold
    the first time); a steady check costs a median of 319 ms (350 ms for the
    40 claims of the largest import set). Of a steady check, elaboration of
    the generated proof is about 90%: median 287 ms (323 ms), up to 4.6 s.
    Kernel replay is a median of 9 ms (14 ms), the statement check 7 ms, the
    axiom audit under 1 ms, and parsing 0.5 ms. All 114 took 162 s: 67 s
    for the first request (most of it waiting for memory before the import),
    66 s of elaboration, and the remaining imports.
    A fresh run of one claim took 2.1–2.5 s; a fresh run of the 40-claim
    batch went past the 5 s cap. So the resident checker saves the import
    on every batch; making checks faster from here means making the
    generated proofs cheaper to elaborate.
  - **Standalone files stay the record:** anyone can re-check a standalone
    certificate file with plain `lean`.
- Verdicts are cached, keyed by the certificate's hash and the pinned Lean and
  Mathlib versions.

Real `method="rubi"` certificates that replay against OSR use the separate
[`lean-osr/`](../../lean-osr/README.md) project. This is opt-in: installing
Verin or building its regular Lean library does not fetch the fork. A
citation is not a proof of the answer, and proof of a narrower region
never upgrades a whole antiderivative certificate.

## The bridge works both ways

- **Verin to Lean:** certificates are structured data, consumed both by
  generated standalone Lean files and by Lean tactics.
- **Lean to Verin (revised 2026-12-17):** through Angreal, a separate Lean
  package in its own repository (Angreal) that connects Lean to any
  untrusted oracle. Its tactics read a goal, ask an oracle out of process (a
  persistent local Verin process over standard input and output, or a web
  server, which is opt-in), and turn the certificate into a proof that Lean's
  kernel checks; the certificate is written into the source, so finished
  proofs need no oracle. In-process linking through Lean's FFI is only a later
  fast path. Verin's Lean library depends on Angreal, never the reverse. A
  local replacement for `polyrith` is the first tactic. Earlier design (in
  process, no subprocess) dropped because a crash in linked code takes down
  the editor and a process boundary is what other systems can use.

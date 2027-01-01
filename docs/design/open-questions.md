# Open questions

## Still to design

- **Kernel internals:** node layout, interning, hashing, registered fact
  slots. Technical choices, decided with measurements.
- **The Lean project's layout,** the rule-to-theorem table format, and the
  certificate encoding. Technical choices.
- **LaTeX input** for the parser.

## Names not yet approved

- The project's final name (Verin is a placeholder).
- The declarations and generator crate names.
- Storage (2026-12-17): `SaveReport`, `SavedWork` (and its `engine_version`,
  `date`, `cache_entries`, `cache_entries_imported`), `CacheStatus` (`state`,
  `directory`, `reason`, `hits`, `misses`, `writes`), `load(..., merge=True)`,
  the environment variables `VERIN_CACHE` and `VERIN_CACHE_DIRECTORY`, the
  declaration field `cacheable`, and the 100 MB cap on cache entries in saves.

## Resolved: budget exhaustion and incompleteness (2026-12-18)

`budget=` is per-call time and memory, with scoped defaults. The work unit
is deferred; there is no `work_limit` setting. Resource exhaustion is an
incomplete result; cancellation still raises. The result inspection API and reasons are in
[evaluation and laziness](evaluation-and-laziness.md#incomplete-results).

## Deferred decisions

- Whether recording is on by default: decided by measured cost.
- Whether conditions convert to `bool`: currently they raise; revisit with real
  users.
- What counts as a "fast" check: measured once the engine exists.
- Evidence in depth: the levels may still change.
- C ABI stability: the rule exists, but nothing is promised yet (the C API
  has `VERIN_ABI_VERSION` 1 and size-prefixed options structs; see
  [the C API](c-api.md)).

## Numbers decisions (2026-12-18; approved)

- `exact(value)` accepts decimal exponent notation and reads a Python float
  by its shortest printed decimal. No `read_as` option on `exact`.
- `Float(value, read_as="printed" | "stored")` requires the choice for text
  and host floats, even at 53 bits or fewer. The choice does not apply to
  Verin values. No implicit floats in arithmetic.
- A guaranteed non-real approximation reports a `ComplexInterval`, with
  guaranteed precision on each of its `.real` and `.imaginary` intervals.

See [Numbers](numbers.md#literal-readings-and-complex-enclosures-approved-2026-12-18)
for the contract and examples.

## Lean replay (2026-12-17, proposed)

Built on the `lean-replay` branch; see [certification](certification.md#as-built-lean-replay-2026-12-17).
To approve:

1. *Environment variable* `VERIN_LEAN_PROJECT`: the built Lean project to check claims in
   (Verin's `lean/` after `lake build`). The approved `lean.install(allow_internet=True)`
   would set it up; until then, the variable.
2. *Trigger:* `minimum_evidence="lean_certified"` makes `certify` run Lean (approved names,
   new behaviour). Alternative: a `level=` argument on `.certify` (not proposed: it would
   duplicate the setting).
3. *Rust names:* `verin_checking::lean::{lean_claim, lean_certify, LeanCertification}`,
   `verin_lean::{LeanClaim, LeanProject, VerdictCache, Verdict, Checked, check}`, the cache
   folder `lean-verdicts-v1/`.
4. *Statement form:* claims with guards are stated as `guards → left defined → right defined
   ∧ left = right`; `expansion`/`factorization` payloads as equal partial values (`(L ↔ R) ∧
   (L → left = right)`). Right?
5. *Process:* one Lean process per batch (not yet the approved persistent process per
   session); `lean --server` or a REPL would make a lone claim cost milliseconds instead of
   seconds.

Questions: should a Lean rejection of a claim Verin proved (a tactic gap) be reported to the
user, or only kept in the reasons? Should verdicts move into `verin-storage`'s cache (today a
separate folder, because `verin-storage` depends on `verin-checking`)?

## Piecewise values (2026-12-17)

Built on the `piecewise` branch; see [piecewise values](piecewise.md). `Piecewise(...,
otherwise=...)` is approved. To approve:

1. *Name* `e.is_complete()`: true when no part, in any branch, is an operation's unevaluated
   result.
2. *Registry property* `unevaluated_operation` (a flag on functions that stand for an
   operation that found no method), read by `is_complete`.
3. *Representation:* the built-in function `piecewise` with flat arguments `v₁, c₁, …` and the
   otherwise branch as a final condition `true`; printed `piecewise(...)` is also parsed.
   Kernel addition: the function property `keeps_argument_guards`.
4. *No distribution at construction:* `f(Piecewise(...))` and sums and products with piecewise
   values stay as built. Proposed instead (not built): `e.distribute_piecewise()` with
   `maximum_branches=` (raises `LimitReached`), lexicographic product of branches, zipping
   when conditions agree.
5. *Semantics:* without an otherwise branch the value is undefined where no condition holds
   (nothing attached, `Undefined` on substitution); a condition undefined where it is asked
   makes the value undefined there; connectives read left to right (`c ∧ d` does not ask `d`
   where `c` is false).
6. *Checker boundary rule:* the derivative claim excludes boundaries of conditions mentioning
   the variable; `taylor_at_points` skips points where the chosen branch is not locally
   stable.

Not yet: `.assume` on a piecewise value rebuilds every branch (a branch the assumption makes
undefined raises instead of dropping); `0·Piecewise(...)` stays a product.

## Linear solves with function entries (2026-12-17)

Built on the `symbolic-solve-speed` branch; measurements in
`docs/measurements/2026-12-17-pydy-solve.md`. To approve:

1. *Calls and applications are generators of the entry domain.* `sin(q(t))`, `q(t)`,
   `f′(t)`, `pi` are read as independent indeterminates, so matrices with them take the
   fraction-free domain path instead of the expression path. Results are identities over
   independent generators, so they stay correct; relations between generators
   (`sin² + cos² = 1`) go unused, as `expand` on the expression path never used them. Roots,
   other non-integer powers, and negative powers stay on the expression path (where
   construction merges `√t·√t` into `t`). Every stored workload result is unchanged; the one
   visible change is `echelon_form` of such matrices, now the fraction-free form symbol
   matrices already get (`matrix((sin(x), 1), (1, cos(x)))` gives
   `matrix((1, cos(x)), (0, -cos(x)·sin(x) + 1))  (-cos(x)·sin(x) + 1 ≠ 0)` instead of the
   identity under the same guard). OK?
2. *The form of symbolic solutions.* Results stay in lowest terms, written expanded as
   `cancel` writes them (lowest terms now costs no gcd when the denominator is a monomial
   times an irreducible polynomial, the PyDy case). That form cannot be faster than symrs on
   PyDy's 2- and 3-link pendulums: for the 3-link system (4 × 4) the fraction-free
   elimination of expanded polynomials alone costs about 20 times symrs's whole solve, and
   writing the 2,600 expanded terms alone costs about 4 times it. symrs (like SymPy's
   `LUsolve`) returns nested, unexpanded expressions. Options: (a) keep expanded lowest
   terms and accept these two workloads slower than symrs; (b) a compact solution form, such
   as entries `numerator / D` with `D = det A` written once and numerators kept as
   unexpanded combinations of the input entries (LU or cofactor form), expanded only when
   asked; equal values would then no longer be guaranteed the same node (it is the
   canonical form question for rational functions again). Proposed: (a) now, (b) as a design
   question for the rational-function canonical form.

## Storage (2026-12-17)

- Unstamped builds (plain `cargo build` without `VERIN_SOURCE_STAMP`) have no
  disk cache. Alternative: identify unstamped builds by a hash of their own
  library file at run time.
- Negative results, checkpoints of long computations, and seeds derived from
  keys are not built.
- When `minimum_evidence` is implemented, it must be part of the cache key or
  checked again on a hit (today a hit would skip the check).
- Calls with pending arguments are not cached (forcing them for the key would
  make caching observable).
- The default `minimum_work` of one second means tests of Python hits need a
  slow computation; Rust tests set it to zero.

## Toolchain findings (2026-12-17)

- A smoke test on macOS proved a lemma end to end with Aeneas and Charon. Verin's
  Lean project pins `leanprover/lean4:v4.36.0` and Mathlib `v4.36.0` to match the
  Aeneas Lean backend.
- Anneal only verifies on x86_64 Linux: its MIR capture refuses other systems and
  targets, and its Lean sandbox is Linux-only. Open: where Anneal runs (an x86_64 Linux
  machine, or an emulated VM, which is untested and likely slow). Nothing needs it until
  the first unsafe fast path exists; until then the code stays free of unsafe.

## Open core-function decisions (2026-12-17)

- ~~`0**0`~~ Decided 2026-12-17: `0**0 = 1`, following Lean (see principles).

Decided as technical (no user-facing change): `0**a = 0` for `Re(a) > 0`; the 10,000-bit
exact budget applies to each reduced numerator and denominator; `sqrt(t)` is `t**(1/2)`.
- **Names from the declarations pipeline (proposed, unapproved):** `to_text(form)` as
  the Rust/C/Python operation behind `str`, `print`, and `to_latex`; Rust traits
  `<Area>Operations` (e.g. `SimplificationOperations`), `<Operation>Options`
  (e.g. `ToTextOptions`), `<Operation><Parameter>` enums (e.g. `ToTextForm` with
  `Pretty`, `Latex`, `Code`), `LazyCalls`/`Lazy` for `ctx.lazy()`,
  `declared_operations()`; `equal_to(other)` for the second parameter; claim kind
  `equivalence` and certificate kind `rewrite_chain` for `simplify`.
- **Names from the test runner (proposed, unapproved):** crates `verin-test-counters`,
  `verin-test-support`, `verin-test-runner`; `verin_test_support::start()` returning
  `RunningTest`; `VERIN_TEST_MEASUREMENTS`; the tier word `"slow"`; recipes
  `test`, `test-slow`, `test-changed`.
- **Names from the arithmetic guaranteed layer (proposed, unapproved, 2026-12-17):**
  `Dyadic` (exact `mantissa * 2^exponent`, odd mantissa, `i64` exponent; Lean core has
  a `Dyadic` too) with `add_rounded`, `subtract_rounded`, `multiply_rounded`,
  `divide_rounded`, `square_root_rounded`, `round`, `from_rational`, `from_parts`,
  `power_of_two`, `multiply_by_power_of_two`; `Rounding` with `Nearest`, `TowardZero`,
  `TowardPositiveInfinity`, `TowardNegativeInfinity` (the `rounding=` strings); `Ball`
  (midpoint-radius, 30-bit outward-rounded radius) with `enclosure`, `compare` (three-valued:
  `Option<Ordering>`), `contains`, `contains_zero`, `square_root`, `power`; `Float`
  (a dyadic with its own precision, MPFR semantics, results paired with MPFR's ternary
  `Ordering`); `ArithmeticError` variants `SquareRootOfNegative`, `ZeroPrecision`,
  `ExponentOutOfRange`, `NegativeRadius`, `NotDetermined`; `Integer::from_sign_and_limbs`,
  `magnitude_limbs`, `is_negative`; `ParseIntegerError::Malformed`/`Interrupted`.
- **Names from printing and parsing (proposed, unapproved):** condition methods the code
  form writes — `less_than`, `less_than_or_equal_to`, `greater_than`,
  `greater_than_or_equal_to`, `element_of`, `implies`; `Condition.true`/`Condition.false`,
  `Tuple(...)`, `hold(...)`, `Function("g", decorations=...)(x)`, `Lambda(arity, body)`,
  `Slot(i)`; one-line notation `_1` (fresh symbols), `#1` (slots), `(#1 ↦ body)`; Rust
  `write_text(ctx, e, Form, &mut String)`, `Form { OneLine, Pretty, Latex, Code }`,
  `CHARACTERS`, `Character`, `Meaning`.
- **Names from sets (proposed, unapproved):** `ExtendedReals`, `ExtendedComplexes`,
  `PositiveReals`, `NonnegativeReals`, `NegativeReals`, `NonpositiveReals`,
  `Interval(start, end, left_open, right_open)`; claim kind `restriction` for `assume`.
- **Names from arithmetic (proposed, unapproved):** `Dyadic`, `Ball`, `Float`, `Rounding`
  (`Nearest`, `TowardZero`, `TowardPositiveInfinity`, `TowardNegativeInfinity`).
- **Python exceptions (proposed):** `StaleExpression`, `InvalidArgument`, `UnknownName`;
  base classes `NotFound(NotImplementedError)`, `UsageError(ValueError)`, `Undefined(ArithmeticError,
  ValueError)`; strict `Integer(1) != 1`.
- **Design questions:** should a guard on one operand reach the other operands
  (`sqrt(t**2).assume(t >= 0) + sqrt(t**2)` keeps the second root today)? Should a
  registered function and a symbol with the same name (`pi`) be an error? Sum print order
  (total degree, numbers last)?
- **Provisional technical decisions to confirm (kernel speed, 2026-12-17):** construction
  rules may depend only on the function, the arguments' structure, and their facts — never
  on settings or other state (this lets an unchanged call be returned after one lookup;
  written into construction-and-conditions.md). Python operator fast paths keep the GIL
  (saves ~600 instructions per call; a very long single construction blocks other Python
  threads; `call`, printing, and constructors still release it).
- **Names from the Python binding, round 2 (proposed, unapproved, 2026-12-17):** relation
  methods `not_equal_to`, `less_than`, `less_than_or_equal_to`, `greater_than`,
  `greater_than_or_equal_to`, `element_of`, `implies` (declared operations in
  `verin-conditions`; `<`, `<=`, `>`, `>=` build the same conditions); classes `Number`,
  `Integer`, `Rational`, `Symbol`, `Function`, `FunctionCall`, `Condition`, `SetExpression`
  as Python classes (from the approved tree); `Settings` (the class of `settings(...)`
  values); `Interval(start, end, left_open=False, right_open=False)` with Python `bool`s or
  `Condition.true`/`Condition.false`; `Cancelled` also a `KeyboardInterrupt`; Rust
  `CancelToken::from_flag`, `verin_api::operation_signature`, `OperationSignature`,
  `ParameterType`.
- **Binding design questions (2026-12-17):** sums, products, and powers are plain
  `Expression`s, not `FunctionCall`s — right? A guarded value takes its value's class
  (`x/x` is an `Integer`) — right? Symbol-free values (numbers, standard sets, condition
  constants) are copied between workspaces instead of raising `WorkspaceMismatch`, so
  module constants such as `Reals` work inside `with Workspace():` — acceptable? `bool(c)`
  raises `UsageError` (a `ValueError`); a Python `bool` given to `&`/`|` raises the same
  with a pointer to `equal_to`.
- **Number theory (from polynomials, 2026-12-17):** is `-7` prime? Lean's `Nat.Prime` says
  the question doesn't arise; Mathlib's `Prime (-7 : ℤ)` is true; SymPy says False. Today
  `primality(-7)` is `NotPrime`. Names proposed for number-theory and polynomials are in
  their hand-in (Modulus, IntegerPolynomial, RationalPolynomial, ModularPolynomial,
  Multivariate*Polynomial, Monomial, MonomialOrder, PrattCertificate, U64Factorization, ...).
- **Names from rewriting (proposed):** `default=` on placeholders; `replace_matching(repeat=,
  order="outermost"|"innermost", maximum_steps=10000)`; claim kind `equivalence_given_rules`;
  Rust `RuleSet`, `RuleEntry`, `Rewrite`, `Order`, `ReplaceOptions`. Question: should rules
  keep placeholder names for printing (needs a kernel text node)?
- **Rules at undefined or unstated values (proposed):** (1) where `becomes` is undefined
  for what matched, as in `x^n` → `x^(n+1)/(n+1)` at `n = -1`, `replace_matching` raises
  `Undefined`. An undefined `where` only keeps the rule from firing. Should an undefined
  replacement do the same? (2) `as_equation` states a placeholder with `matches=Matrix`
  and no domain for every complex number, so the equation says nothing about the matrices
  the rule rewrites. No set holds the matrices of every shape; should such a rule need a
  domain before it is stated?
- **Names from elementary functions (proposed):** glyphs `ℯ` (for `E`) and `ⅈ` (for `I`),
  since plain `e`/`i` are ordinary symbols; `I` is `(-1)**(1/2)` and `exp(1)` is `E`; the
  function property `"enclosure"`. `E**x` and `exp(x)` are one form (decided
  2026-12-17: `E^u` constructs `exp(u)`; the function property `"exponential_base"`
  is proposed). Should core drop calls of total functions (`0·sin(x)` → 0, `π·π⁻¹` → 1) via a "total"
  function property (changes the proved core table)?
- **Further elementary-function rules:** Should `sinh(iπ/2) = i` and the
  hyperbolic functions' `2πi`-periodicity fold? Should there be a complex
  extension of the two-coordinate `arctan`?
- **Storage names and settings (2026-12-17):** unstamped dev builds have no cache (the build
  identity includes a source hash from `just/source_stamp.py`). Proposed names: `SaveReport`,
  `SavedWork`, `CacheStatus`, `load(path, merge=True)`, `VERIN_CACHE=on|off`,
  `VERIN_CACHE_DIRECTORY`, declaration field `cacheable`, 100 MB cap on cache entries in saves.
- **Speed round 2 (2026-12-17):** proposed names `NodeKind`, `Ctx::node_kind`,
  `Ctx::construct_with_kind`, `ConstructionRecord`, `Recorder::flush`. Recording now costs
  +7.7% (was +15.8%): is that low enough to be on by default (certification.md says "a few
  percent")?
- **Names from algebra (proposed, unapproved, 2026-12-17):** operations `expand`, `factor`,
  `cancel`, `together` (methods) and `gcd(expression, other)` (free function, symmetric);
  claim kinds `equivalence` (expand, cancel, together), `factorization`,
  `greatest_common_divisor`; certificate kinds `expansion` and `factorization` (payload
  `[input, result]`) and `gcd_cofactors` (`[a, b, g, a/g, b/g]` plus optional Bézout
  `[s, t]`); checker names `polynomial_identity` and `gcd_cofactors`; Rust
  `verin_algebra::OPERATIONS`. No options yet; proposed next: `variables=` (generators to
  treat as polynomial variables, the rest as coefficients), `extension=` / `modulus=` on
  `factor` and `gcd`, `deep=` on `expand`. Questions: the design lists `expand` as deferred
  by default, but it is eager for now (no `coefficient_of`/`degree` shortcuts exist, and a
  pending value has no facts yet) — keep eager until the shortcuts land? `gcd` normalizes
  like Mathematica and SymPy over the integers (`gcd(2x + 2, 4x + 4) = 2x + 2`; rational
  contents: gcd of numerators over lcm of denominators) rather than Mathlib's monic gcd
  over `ℚ[X]` — right? Guards for cancelled linear factors read `x ≠ 1`, others `f ≠ 0`.
- **Checker with boxes (2026-12-17):** tolerance `2^-(p/2)` for approximate agreement and the
  precision schedule 64/128/256 bits; `I` has an exact enclosure `0 + 1i`; the sampler now draws
  larger and more often complex points (to catch branch-cut errors like `log(exp z) = z`).
  Question: should box checks deliberately aim sample points near branch cuts and periods?
- **Benchmarks (2026-12-17):** stored symrs numbers come from a 2026-12-13 screening run with
  an inferred commit; re-store against a recorded current symrs main build? Should Python
  workloads join the harness (Verin's Python layer), fast SymPy-suite tests come in as Verin-only
  regression items, and allocation counts get an opt-in run? sympy_benchmarks has no license, so
  only pointers are stored.
- **Enclosure speed follow-ups (2026-12-17):** `Ball` operations in verin-arithmetic cost
  10–50k instructions each (allocations in `Scaled::round`) and now dominate the checker's box
  time — to fix after the arithmetic proofs land (it touches the frozen crate). Should the
  new fixed-point limb code (`elementary-functions/src/enclosure/limbs.rs`) move into
  verin-arithmetic and be verified?
- **Multivariate polynomials (2026-12-17):** proposed names `MultivariateIntegerPolynomial::{gcd,
  factor, square_free_decomposition, content_in}`, `MultivariateIntegerFactorization`,
  `MultivariateIrreducibilityEvidence::{Univariate, Linear, Evaluation}`. Zippel sparse gcd for
  inputs dense in many variables (Brown blows up there) — schedule it?
- **Long sums (2026-12-17):** kernel extension names `RuleOutcome::Canonical`,
  `Construction::added_to_settled`, `Ctx::kind_range`. Products, merging two long sums, and
  incremental hash/facts are not done yet.
- **Linear algebra (2026-12-17):** names to approve — the `matrix` function, `identity_matrix`,
  `zero_matrix`, `shape`, `entry` (0-based), `transpose`, `matrix_add`, `matrix_multiply`,
  `trace`, `determinant`, `inverse`, `linear_solve`, `row_reduce`, `pivot_columns`, `rank`,
  `null_space`, `characteristic_polynomial`; Python `Matrix`, `Matrix.identity(size)`,
  `Matrix.zeros(rows, columns)`, `M[i, j]`; certificate kinds `determinant`, `inverse`,
  `linear_solution`, `row_reduction`, `kernel_vectors`, `characteristic_polynomial`; checker
  `matrix_at_points`. Questions: a dedicated `NoSolution` error kind (today `Undefined`)?
  Should `*` on matrices go through `Multiply` construction (a matrix hook) rather than a
  separate `matrix_multiply`? Per-pivot guards can be stricter than needed.
- **Names from complex parts (proposed, unapproved, 2026-12-17; see
  [complex-part rules](complex-part-rules.md)):** methods `conjugate`, `real_part`,
  `imaginary_part`, `sign`, `phase` (approved: `magnitude` and `abs`). Reasons:
  `conjugate` is the name in SymPy, NumPy (`np.conjugate`), and Python's own
  `complex.conjugate()`; `real_part`/`imaginary_part` are full words, and the short
  `real`/`imag` would read like the domain `Reals` or a property; `sign` is universal
  (SymPy, NumPy, Mathematica `Sign`); `phase` rather than `argument` or `arg`, because
  `e.arguments` already means a call's arguments and `cmath.phase` is Python's own
  name for it. No generated `abs` free function (it would shadow Python's built-in
  `abs`); Python's `abs(e)` reaches `magnitude` through `__abs__`. Printed forms:
  `|x|` (one-line, parsed back), `conjugate(x)`, `real_part(x)`, `imaginary_part(x)`,
  `sign(x)`, `phase(x)`; LaTeX `\left|x\right|`, `\overline{x}`, `\operatorname{Re}`,
  `\operatorname{Im}`, `\operatorname{sgn}`, `\arg`; code form `abs(x)`,
  `x.conjugate()` and so on. Semantics to confirm: `sign(0) = 0`, `phase(0)` raises
  `Undefined`, `phase` in `(-π, π]`; `real_part`/`imaginary_part` distribute over sums
  and `conjugate` is pushed inward through `+`, `·`, `exp`, `sin`, `cos`, `tan`, and
  integer powers; `|t - s|` and `sign(t - s)` choose one sign of the sum (`|s - t|`).
  Technical notes: `|x|²` and `x²` for real `x` stay two nodes; only `abs` has a
  built-in function id (the other five are found by name).
- **`is_positive_definite` (proposed semantics, not built, 2026-12-17):** a condition,
  not a `bool`/`None`. For a square `M`, `is_positive_definite(M)` is Mathlib's
  `Matrix.PosDef`: `M` is Hermitian and every leading principal minor is `> 0`
  (Sylvester's criterion, valid for Hermitian matrices), built as the conjunction
  `m_ij = conjugate(m_ji)` (for `i < j`, plus `imaginary_part(m_ii) = 0`, both dropped
  where the facts decide them) `∧ D_1 > 0 ∧ … ∧ D_n > 0`. Under Mathlib's
  `ComplexOrder`, `D_k > 0` already says `D_k` is real, so the condition needs no
  extra realness clauses. Examples: the suite's 3 × 3 `A` of complex symbols gives
  `a01 = conjugate(a10) ∧ a02 = conjugate(a20) ∧ a12 = conjugate(a21) ∧
  imaginary_part(a00) = 0 ∧ … ∧ a00 > 0 ∧ a00·a11 - a01·a10 > 0 ∧ det(A) > 0`;
  `A_sym` drops the off-diagonal clauses to `imaginary_part(a01) = 0` and so on; a
  numeric matrix reduces to `true`/`false`. *Choice to approve:* SymPy and
  Mathematica call a non-Hermitian `M` positive definite when its Hermitian part
  `(M + Mᴴ)/2` is (`Re(xᴴMx) > 0`); Mathlib requires Hermitian. Proposed: follow
  Mathlib (the certified definition; what most texts mean), and offer the other
  reading as `is_positive_definite(hermitian_part(M))`. Needs the complex parts
  (this branch) and `determinant` (built). Certificate: the minors and the
  Hermitian clauses, checked by `matrix_at_points`. The slow `TimeIsPositiveDefinite*`
  items (`method='CH'`, `'LDL'`, `'eigen'`) failed in both SymPy and symrs and stay
  blocked; the method choice would be an internal algorithm, not an option.
- **Registry coupling (found 2026-12-17):** `verin_checking::register` attaches claims to
  operations by name, so any test registry with checking must also register every area checking
  knows (algebra's tests broke when linear algebra landed). Fixed the same day:
  `RegistryBuilder::checker_if_registered` (name to approve) keeps a checker only if its operation
  is implemented; a `verin` test makes sure the full registry keeps every checker.
- **Registry build cost (2026-12-17, `docs/measurements/2026-12-17-registry-build.md`):**
  the build is now about 181,000 instructions in release (1.2 million in the debug test
  runner), about 520 per function and 780 per operation, linear except `finish`'s name
  sort. What remains, each needing a decision:
  - *Static names (public API change, to approve):* `FunctionDescriptor::name` and
    `CertificateKindDescriptor::name` are `String`, but every area passes a literal; as
    `&'static str` (or `Cow<'static, str>` if a runtime-named function ever appears) the
    92 name allocations, most of the 147 left, and their frees on drop would go.
  - *Debug builds:* the test runner's count is a debug build, where generic code
    (`finish`'s sort, hashing) costs 5–10x release; `[profile.dev.package.verin-kernel]
    opt-level = 1` would cut every test's kernel cost at some kernel compile time. Not
    measured here.
  - *Import time:* the registry is under 1% of a release `import verin` (109 million
    instructions, about 13 ms); `-X importtime` puts Python's `dataclasses` (with
    `inspect` and `re`) at about half of it.
- **Allocation in the verified arithmetic (2026-12-17):** 30–40% of heuristic-gcd time and most
  of the checker's ball time is `malloc`, because every `Integer`/`Ball` operation allocates.
  In-place operations in verin-arithmetic are the next big win, but the crate is now fully
  proved in Lean: changing it means re-proving the touched functions. Also to
  review: the new hand-written soundness arguments for the heuristic gcd's smaller evaluation
  point and cofactor route (`crates/polynomials/src/multivariate/gcd/heuristic/mod.rs`) —
  candidates for Lean statements.
- **Resultants (2026-12-17):** names `pseudo_remainder`, `subresultants` (returns a List),
  `resultant`, `discriminant` (method; raises for constants where SymPy returns 0), `degree`
  (total degree in listed variables), core `MultivariateGaussianPolynomial`. Benchmark mapping:
  SymPy's `Poly(x, xs)` / `.is_linear` items map to `degree(...)` / `degree(...) <= 1` since
  Verin has no expression-level polynomial type — confirm. Checkers for these not built yet.
- **Resultant checkers (2026-12-17):** built; certificate kinds `pseudo_division`, `resultant`,
  `discriminant`, `subresultant_sequence`, `degree`; checkers `pseudo_division`,
  `sylvester_determinants`, `degree_count`. `degree` with a repeated variable now raises
  `InvalidArgument` (it counted the variable twice; the checker caught it).
- **Canonical powers (2026-12-17):** positive rational bases are now canonical (`12^(1/2) →
  2·3^(1/2)`, `4^(1/4) → 2^(1/2)`, `√2·√3 → √6`, rationalized denominators; unique by
  `Verin.Rules.radicalUnique`, up to the factorization budget). Still open: `(c·z)^b = c^b·z^b` for `c > 0`; splitting
  `exp(z + qπi)`; `log(c·(-1)^f) = log c + fπi`; `log` of a negative rational; and
  `(-2)^x`. Relations between roots of unity (`(-1)^(2/3) - (-1)^(1/3) + 1 = 0`) are not reduced.
- **Kernel trust for canonical terms (2026-12-17):** after polynomial reading, about 54% of
  SUBRES_LinearDense[1] is building results (interning products, facts, integer nodes, intern
  table growth in fresh workspaces). A kernel entry point for areas to submit terms they vouch are
  canonical would cut it — a decision about what the kernel trusts (debug builds could verify).
- **Canonical radicals (2026-12-17):** built in SymPy's convention: rationalized denominators
  (`2^(-1/2)` → `√2/2`; Mathematica keeps `1/Sqrt[2]`), equal exponents merge in products
  (`√2·√3` → `√6`), squarefree pairwise-coprime bases, Lean uniqueness theorem
  `radicalUnique`. Confirm the convention. Canonical only up to a factoring budget for numbers
  above 64 bits (trial division below 2^12). With symbolic exponents equal values can still
  differ (`2^x·√6` vs `2^(x+1/2)·√3`).
- **Linear algebra, second batch (2026-12-17):** names to approve — `matrix_power(matrix,
  exponent)` (integer exponent; negative inverts, guarded by `determinant ≠ 0`), `echelon_form`
  (fraction-free: Bareiss below the pivots, guarded by each pivot ≠ 0; not unique, so it differs
  from SymPy's rows by nonzero factors), `row_space` / `column_space` (lists of `1 × n` / `m × 1`
  matrices), `cofactor(matrix, row, column)` (0-based), `cofactor_matrix`, `adjugate`,
  `is_nilpotent` (returns a condition: `true`/`false` for numbers, otherwise the vanishing
  characteristic coefficients, one equation per distinct base; over `ℚ[x]` the gcd decides);
  certificate kinds of the same names; LaTeX matrices print as `\begin{pmatrix} a & b \\ c & d
  \end{pmatrix}` (SymPy: `\left[\begin{matrix} … \end{matrix}\right]`). Questions: one-line
  form stays `matrix((a, b), (c, d))` — or `[[a, b], [c, d]]` (the parser would then need to
  read it)? Is `matrix_power` the name, or should `**` on matrices reach it through `Power`
  construction (as for `matrix_multiply`)? Positive definiteness is not built: symbols default
  to `Complexes` and Verin has no `conjugate`/`real_part`, so the Hermitian part SymPy tests,
  `(M + Mᴴ)/2`, can't be written for symbolic entries — needs `conjugate` first, or a decision
  to define it only for Hermitian (or real-domain) matrices. Large-coefficient powers run
  modulo primes `p ≡ 3 (mod 4)` below `2^31` with Garner recombination, from a 1-norm bound
  (`n^(k−1)·s^k`) — candidate for a Lean statement.
- **Derivatives (2026-12-17, see [derivatives](derivatives.md)):** names to approve —
  `derivative(expression, variable, order=1)` (method; Python `e.derivative(x, 2)` or
  `order=2`; mixed partials by chaining, since declarations have no variadic parameters:
  SymPy's `diff(e, x, y)` / `diff(e, (x, n))` and Mathematica's `D[f, x, y]` would need
  them — add variadic `variables` instead?), `jacobian(matrix, variables)` (method on the
  vector, as SymPy's `Matrix.jacobian`; a free function `jacobian(v, xs)` is the
  alternative), the option name `order` (SymPy's positional count; Mathematica `{x, n}`),
  claim kinds and certificate kinds `derivative` and `jacobian`, checker
  `taylor_at_points`, Rust `CalculusOperations`, `DerivativeOptions`, `JacobianOptions`.
  Questions: (1) decided 2026-12-17: guards (see the branch-cut entries below). (2) A dropped term whose power has an exponent of unknown
  sign adds no guard (the exact condition `b ≠ 0 ∨ Re(w) > 0 ∨ w = 0` is unwieldy) — accept,
  or guard `b ≠ 0` (too strict)? (3) `derivative` of a matrix differentiates entries — keep?
  (4) Derivatives with respect to symbols with `Integers` domains are formal (allowed) —
  or raise? (5) Undefined functions: built 2026-12-17; their proposals are listed below.
- **Benchmark data by pointer (2026-12-17):** workloads may name a data file of a
  non-redistributable source (`program.data`, a path inside a sympy_benchmarks checkout
  named by `VERIN_SYMPY_BENCHMARKS`); without the checkout they are skipped with a note.
  Names to approve: `data`, `VERIN_SYMPY_BENCHMARKS`. Setup reads SymPy `srepr` text with
  a small reader in the harness (`crates/benchmarks/src/srepr.rs`).
- **Gait2D (2026-12-17):** `slow_benchmarks.core.diff:Gait2DDerivatives` needs `Abs` (156
  calls on symbolic arguments) and so stays blocked on `elementary-functions`. Its symbols
  are complex in SymPy, where `Abs` is not complex-differentiable; SymPy's derivative goes
  through `re`/`im`. Proposed: `abs` with the rule `abs(u)′ = sign(u)·u′` only for real `u`
  (guard `u ∈ Reals`, `u ≠ 0`), and the workload declares its symbols real (they are
  physical quantities) — confirm before `abs` lands.
- **Structural operations (proposed, unapproved, 2026-12-17):** methods `free_symbols()`,
  `operation_count(unique=False)`, `substitute(replacements)`, `substitute_exact(replacements)`,
  `lift_repeated()` (the first and last three reuse symrs's native names; `unique=` mirrors
  `walk(unique=)`). Claim kinds `substitution` and `lifted_definitions`, certificate kind
  `lifted_definitions`, checker `substitute_back`. The declaration type `Mapping(K, V)` (a Python
  `dict`; parameters only). Rust `LiftedExpression { definitions, expression }`. Questions:
  - Should Python wrap `lift_repeated`'s flat list `[reduced, s1, v1, ...]` in a
    `LiftedExpression` with `.definitions` and `.expression`?
  - Should `free_symbols` be a property returning a frozenset (SymPy's form) instead of a
    method returning a sorted list?
  - Should `free_symbols` include an undefined function's head (`q` in `q(t)`, as today)?
  - Should a list of expressions be passed to `lift_repeated` as a tuple (today), or should
    there be a free function over several expressions?
  - Should a sum be shared with its negation, as SymPy does (`x0` and `-x0`)? That breaks the
    exact round trip unless `-(a - b)` distributes in construction.
  - Should `operation_count` follow Verin's form (today: `x - y` is 2) or the printed operators
    like SymPy?
  - ~~Python has no way yet to build a call of an undefined function~~: `Function("q")(t)`
    built 2026-12-17 (below).
- **Benchmarks still blocked (2026-12-17):** `KalmanFilterMatrixEquationCSE` needs matrix
  symbols and unevaluated matrix expressions (`MatAdd`, `MatMul`, `Inverse`). `lambdify`
  creation and evaluation need numeric code generation: a compiled or interpreted evaluator
  over `lift_repeated`'s definitions (the straight-line program), a numeric argument
  convention, and a design for the Python-facing function object.

- **Algebraic numbers (approved direction 2026-12-17):** Verin gets a first-class exact value
  for "the k-th root of an integer polynomial p", certified by a proved isolating interval or
  box (like SymPy's `CRootOf` and Mathematica's `Root`). The specifics remain open for review
  (radical preference by degree, root order and indexing, the name, arithmetic representation)
  before they are final; see `docs/design/algebraic-numbers.md` once written.

- **Undefined functions (built 2026-12-17; proposals for review).** `Function("q1")(t)` per
  the approved syntax; details proposed, with reasons:
  - **Representation:** a declared function is the symbol `q1` with domain
    `Functions(codomain, arity)` (a new set in `verin-sets`; any arity is `tuple()`). Reason: it
    reuses the symbol table (identity by name and decorations, `NameConflict`, cache keys,
    saving) with one kernel hook and no new node kind. Consequence: `Symbol("q1")` and
    `Function("q1")` clash. Names to approve: the set `Functions(codomain, arity)`, the Python
    helper `Functions(codomain=Complexes, arity=None)`.
  - **Keywords** `arity=` (any number of arguments by default) and `codomain=` (default
    `Complexes`), as `Symbol`'s `domain=`; `decorations=` as on `Symbol`.
  - **Wrong arity raises** `InvalidArgument` (`'q1' takes 1 argument but was given 2`) when an
    arity is declared. Alternative: allow it (SymPy allows `f(x)` and `f(x, y)` for one
    `Function('f')`, which is what `arity=None` gives).
  - **Totality:** a declared function is total on its arguments (Lean's `f : ℂ → ℂ`), so
    `q1(t) - q1(t)` is `0` with no guard (new theorem `Verin.Rules.applicationDomain`). A
    plain symbol applied as a head (what the parser built for `f(t)` with an unknown `f`
    before) keeps no facts and does not cancel; should the parser instead raise for an
    unknown call, as the approved parsing design says ("an unknown call raises")? Today an
    existing plain symbol called is still applied.
  - **Derivative head** `derivative_of(f, i)`, `i` counted from 1 (as in `∂₁f`; Mathematica
    uses `Derivative[1, 0][f]`, a multi-index, which we could adopt instead). Nested partials
    are kept with inner positions not exceeding outer ones (mixed partials commute: smooth
    undefined functions). `derivative_of` is a Python free function (the code form
    `derivative_of(q1, 1)(t)`), justified as mathematical notation for a `Function` value;
    alternative: a method `q1.derivative_of(1)` or `q1.partial(1)`.
  - **Facts of derivatives:** `∂ᵢf` has codomain `Reals` if `f`'s values are real, else
    `Complexes`; sign facts are not inherited.
  - **Printing:** `q1′(t)`, `q1″(t)`, `q1‴(t)`, `q1⁗(t)`, then repeated `′`; `∂₁f(x, y)` for
    several arguments, outermost derivative first (`∂₂∂₁f`); LaTeX `q_1'(t)`-style primes up to
    three then `^{(n)}`, and `\partial_{1} f`. The head alone prints `derivative_of(f, 1)`
    (not `f′`). Parsing reads `f′(t)` as a derivative only when no symbol `f′` exists (primes
    are also a name decoration, approved as "a name, not a derivative"): a declared `f′` wins,
    an ambiguity to confirm. `∂` joins the character table.
  - **Derivative with respect to a call:** any call of a declared function or of its
    derivatives may be a variable (SymPy allows `diff(L, q1(t).diff(t))`), meaning "replace
    by a fresh symbol, differentiate, put back"; other calls of the same function and its
    derivatives are independent of it.
  - **Substitution:** `substitute` accepts calls of derivatives as keys and replaces calls
    whole, so `{q(t): x}` leaves `q′(t)` (SymPy gives `Subs(...)` objects there).
  - **`free_symbols`** keeps including the head (`q` for `q(t)` and `q′(t)`), as recorded in
    rewriting; **`operation_count`** counts a derivative head as one call (`q′(t)` is 2).
  - **Python:** `FunctionCall.function` and `.arguments` are properties (approved names) on
    `FunctionCall` only; `Function.__call__` builds calls for any function value (`sin` too).
  - **Checker:** undefined functions sampled as random polynomials (degree 3 for up to two
    arguments, 2 for three or four, 1 beyond), fixed per check.
- **Undefined functions (approved 2026-12-17, subject to review of the new parts):** `Function("q1")` / `q1(t)` builds a `FunctionCall` (as in expressions-and-types).
  Still to review: per-workspace declaration, `arity=`, `codomain=`, `derivative_of(f, i)` and
  its printed forms `f′`/`∂₁f`, derivatives with respect to a call, wrong-arity behaviour.
- **Eigenvalues deferred (2026-12-17):** beyond the bones; algebraic numbers stop at the number
  core (root values, isolation, comparison, arithmetic).
- **Partial answers (decided 2026-12-17):** a piecewise value whose unsolved branches are the
  unevaluated operation, with an "otherwise" branch when the unsolved set can't be described
  (see integration.md). Still to name: the completeness query (proposed `.is_complete()`, see
  [piecewise values](#piecewise-values-2026-12-17)).
  before they are final; see [algebraic numbers](algebraic-numbers.md). To approve (each
  proposed and built on the `algebraic-numbers` branch, 2026-12-17):
  1. *Node:* `root(#1 ↦ p(#1), k)`, a call of the function `root` with the polynomial as an
     anonymous function (Mathematica's form; no disguised free symbol as in SymPy's
     `CRootOf(x**3 - x - 1, 0)`); `p` irreducible, primitive, positive leading coefficient;
     equality is node identity; the isolating interval is derived data in a per-thread cache
     keyed by the polynomial, not part of the node.
  2. *Folding:* degree 1 → rational, degree 2 → quadratic formula in canonical radicals,
     irreducible binomials `a xⁿ + b` → `|b/a|^(1/n)·(-1)^t`; degree ≥ 3 otherwise stays a root
     value (no Cardano/Ferrari). Open: fold other radical products (cyclotomic factors, e.g.
     `(-1)^(2/7)`), which today have two forms.
  3. *Order and index:* real ascending, then real part, then |imaginary part|, negative
     imaginary first (conjugates adjacent); index from 0 (SymPy, Verin's `entry`), with
     multiplicity.
  4. *Arithmetic:* sums/products of roots stay expressions; explicit
     `minimal_polynomial(expression, variable)` and `to_root(expression)` by quotient elimination
     (built, names still proposed).
  5. *Names:* function `root`; methods `root_of(variable, index)`, `all_roots(variable)`,
     `real_roots(variable)`; certificate kind `root_isolation`; checker `root_counts`; registry
     property `constant_enclosure`; crate `verin-algebraic-numbers` and area `AlgebraicNumbers`
     (a new crate beyond the approved 31; could merge into `algebra`); polynomial API
     `IntegerPolynomial::{isolate_real_roots, isolate_roots, refine_real_root,
     refine_complex_root, real_root_count, complex_root_count, sign_at}`, `compare_roots`,
     `RealInterval`, `ComplexBox`, `RootIsolation`, `RootLocation`, `PolynomialError::Undecided`.
  6. *Built since (2026-12-17, second round):* Newton refinement checked by one count; the
     exact tie test for irrational equal real parts (pair-sum resultants
     `Res_x(p(x), p(y − x))`); `verin_proved` `root_isolation` certificates (payload
     `[p, selection, values, order, factor...]`, selection `-1` all / `-2` real / `n` index);
     Lean lemmas `signChangeRoot`, `descartesAtMostOne`, `isolatedRoot`, `sturmCommonRoot`,
     `sturmChainStart` (module `Verin.Rules.RootIsolation`) and must-fail
     `signChangeNotIsolating`; parsing of slots `#n` and lambdas `(#1 ↦ body)` (new
     character `↦`, token names `Slot`, `MapsTo`).
  7. *Follow-ups built:* certify cross-pair ties by unordered Newton sums and Sturm;
     `algebraic_value` certificates for the two explicit operations (proposed name), with
     exact quotient reduction, lifted modular irreducibility witnesses and isolation.
  8. *Not done:* comparisons through `ctx.decide`; a short display form;
     eigenvalues (out of this stage).
## Series expansions (2026-12-17)

Built on the `series` branch; see [series expansions](series.md). Approved in
the symrs design and followed: `series_expansion(x, at=, up_to=, side=)`,
inclusive `up_to`, `without_big_o`, `big_o`, `up_to`, `coefficient_of`,
printing most significant term first. Verin's rule that an unbounded
expansion raises replaces symrs's default `up_to=5`. To approve:

1. *Head* `truncated_series(x, a, side, start, order, logs, c₀, …)` (dense,
   canonical) for the value, and `big_o()` returning the same head with no
   coefficients (no separate `BigO` head). Python class `SeriesExpansion` for
   it is not built yet, so `.big_o` and `.up_to` are methods for now.
2. *Keyword-only* `at=`, `up_to=`, `side=` (the symrs page left it open).
3. *Remainder on the result's grid:* `up_to=3/2` for `√x·(1 + x)` gives
   `O(x²)`, not `O(x^(5/2))`: the remainder is the next multiple of `1/q`.
4. *Left side in powers of `a - x`* (fractional powers of a positive number),
   printed with `x → a⁻`; one-sided remainders print `O(x³, x → 0⁺)`.
5. *Two-sided expansions at branch points raise* (`InvalidArgument` naming
   `side`) unless the split holds near the point (`v = 1`, real `W`,
   `W(0) > 0`); a number on a cut raises; a symbolic value on a possible cut
   gets the guard `¬(c ∈ NonpositiveReals)`.
6. *Checker* `taylor_coefficients`, claim and certificate kind
   `series_expansion`; Laurent, Puiseux, and log claims are `unsupported`
   until jets carry a valuation.
7. *Coefficient form:* symbolic coefficients are kept as expanded,
   collected polynomials in their atoms (`sin(2)`, `cos(2)`, parameters,
   `log t`), as SymPy's ring series does; built this way because unexpanded
   construction-built products grew with every term (43,515 printed
   characters for the ten coefficients of `sin(a² - a/3 + 2)⁵·exp(a³ - a/2)`,
   1,491 expanded) and cost more. Relations between atoms
   (`sin(2)² + cos(2)² = 1`) are not used.
8. *Arithmetic on series values* (`s + t`, `s * t`, approved) needs either a
   construction hook so `Add` and `Multiply` hand series arguments to the
   series engine (a per-argument check in the hot path) or binding-level
   operators on the `SeriesExpansion` class calling a series operation. The
   engine has the arithmetic; neither surface is built.
9. *Parsing the printed form* (built): `O(...)` is read as a remainder only
   as one whole term of the whole expression and only when no function or
   symbol is named `O`; the approach `x → a`, `x → a⁺`, `x → a⁻`, `x → ∞`,
   `x → -∞` follows the remainder, and the printer writes it whenever the
   remainder alone does not place the expansion (one-sided, `±∞`, a point
   that is not a number, a remainder `1`). Names to approve: the internal
   head `series_from_parts(terms, remainder[, variable, point, side])` the
   parser builds for the calculus area, and `→` ("rightwards arrow",
   `\to`) in the character table. Terms past the remainder are absorbed
   (`x + x⁵ + O(x³)` reads as `x + O(x³)`), as in SymPy; or should that
   raise?
10. *Not built:* `derivative` and `integral` of a series, composition
   of series values, undefined functions (`f(x)` expanded through `derivative_of` heads),
   `arctan`/`artanh` at their logarithmic branch points, exp-log
   (transseries) terms that limits at infinity need.

## C API (2026-12-17)

Built in `crates/c`, described in [the C API](c-api.md). Everything below needs
approval.

- **A context object** (`verin_context`, closed with `verin_context_free`):
  the approved design says only workspaces and stepped lazy computations need
  closing; a C function cannot take the Rust call-scope closure, so the
  context is that scope made explicit (settings, cancellation, last error). OK?
- **Options structs start with `size_t size`** (set by `verin_<name>_options_init`),
  and Verin reads only the fields it covers, so adding an option never breaks a
  published signature; NULL options are all defaults. The brief asked for a
  struct-free ABI, the approved design for options structs with init
  functions: this keeps the structs and makes them extensible. Alternative:
  opaque options objects with setters (struct-free, but one more object to
  free per call site).
- **Integer arguments are `int64_t`, integer results integer expressions**
  (exact at any size). Alternatives: integer expressions both ways (uniform,
  but `entry(m, 0, 1)` needs two extra calls in C), or `int64_t` both ways
  (results would need an overflow error).
- **Choices are `int32_t` constants numbered from 1, 0 meaning absent**
  (`VERIN_TO_TEXT_FORM_LATEX`, `VERIN_TO_TEXT_FORM_ABSENT`).
- **Error object owned by the context,** valid until its next call; statuses are
  the six categories (`VERIN_OK` 0, `VERIN_MATHEMATICAL_ERROR` 1 ...
  `VERIN_INTERNAL_ERROR` 6); kinds numbered `category * 100 + n`
  (`VERIN_ERROR_UNDEFINED` 101, `VERIN_ERROR_STALE_EXPRESSION` 503 (Python's
  name for the kernel's `StaleHandle`), `VERIN_ERROR_INTERNAL_ERROR` 600, ...).
- **Strings:** pointer and byte length in (`VERIN_NUL_TERMINATED` = `SIZE_MAX`
  for C literals); owned, NUL-terminated, length-out results freed with
  `verin_text_free`; bytes with `verin_bytes_free`.
- **`verin_value`** (owned values for lists, mappings, certificates, optionals,
  and the generic entry point), kinds `VERIN_VALUE_EXPRESSION` 1 ...
  `VERIN_VALUE_NOTHING` 8; constructors `verin_value_new_*`, readers
  `verin_value_<kind>`, `verin_value_list_length`, `verin_value_list_item`
  (borrowed), `verin_value_free`.
- **Names:** `verin_workspace_new`/`_free`, `verin_context_new`/`_free`/`_error`/
  `_cancel`/`_set_time_limit`/`_set_memory_limit`/`_set_memory_limit_engine`
  (0 removes a limit; seconds as `double`), `verin_use_cache`,
  `verin_symbol` with `verin_symbol_options` (`domain`), `verin_integer`,
  `verin_integer_from_text`, `verin_rational`, `verin_integer_to_int64`,
  `verin_add`, `verin_subtract`, `verin_multiply`, `verin_divide`,
  `verin_power`, `verin_negate`, `verin_construct` (a function by name),
  `verin_error_category`/`_kind`/`_kind_name`/`_message`/`_name`/`_parameter`/
  `_suggestion_count`/`_suggestion`/`_condition`/`_claim`/`_counterexample`,
  `verin_live_objects`, `verin_abi_version`, `verin_version`,
  `verin_status_name`, `VERIN_NO_EXPRESSION`, `verin_truth` with `VERIN_FALSE`,
  `VERIN_TRUE`, `VERIN_UNKNOWN`.
- **Generated names:** `verin_<name>`, `verin_<name>_lazy`,
  `verin_<name>_options`, `verin_<name>_options_init`, `verin_<name>_<parameter>`
  for choice types; reserved C/C++ words get `_value` (`default_value`);
  `result` and `result_length` for outputs.
- **The generic entry point and descriptions:** `verin_operation_call`
  (approved name) fills trailing defaults and checks types;
  `verin_declared_operation_count`/`_name`/`_result_type`/`_parameter_count`/
  `_parameter_name`/`_parameter_type`/`_parameter_default`, with type
  spellings `list[expression]`, `mapping[a, b]`, `optional[...]`,
  `choice[a, b]`. (`verin_operation_count` was taken: `operation_count` is a
  declared operation.)
- **The `VALU` format** (version 1) for `verin_value_serialize` and
  `verin_value_deserialize`.
- **Headers:** `verin.h` plus one generated `verin/<area>.h` per area (the brief
  said one header; this keeps "adding an operation rewrites only its area"
  true for C too). Programs include only `verin.h`.
- **Disk cache:** a C workspace attaches the process cache, as in Python. Should
  C default to off instead (hosts may not expect files written)?
- **Shared arithmetic:** subtract, divide, and negate are defined in each binding
  (Python's `expression.rs`, C's `exports/expressions.rs`). Move them into the
  public Rust API (`ctx.subtract`, `ctx.divide`, `ctx.negate`) so there is one
  definition?
- **Not built:** workspace restart, stepping lazy computations, settings beyond
  limits, `.resume` after a limit, reading expression structure, decorations,
  `.assume`, steps and certificates, saving and loading, cache status.
- **C context (approved 2026-12-17):** an explicit `verin_context` closed with
  `verin_context_free` (settings, cancellation, last error). The other C conventions in
  `c-api.md` still need review.
- **Branch cuts (decided 2026-12-17):** guards on formulas valid only off a cut, for
  `derivative` and `integrate` (see integration.md). Supersedes derivative open question 2.
- **Branch-cut guards in `derivative` (as built 2026-12-17, proposed; see
  [derivatives](derivatives.md#branch-cuts-as-built-2026-12-17)):** the guard is
  `¬(w ∈ NonpositiveReals)` (Mathlib's `w ∈ slitPlane`) with `w` = `u` (`log`, powers,
  `phase`), `1 - u²` (`arcsin`, `arccos`, `artanh`), `1 + u²` (`arctan`, `arsinh`), `u - 1`
  (`arcosh`); `x > 0 ∨ y ≠ 0` for `arctan(x=x, y=y)`. No new names. Questions: (1) print
  `¬(w ∈ S)` as `w ∉ S` (one-line and LaTeX, parsed back), and/or `NonpositiveReals` as
  `(-∞, 0]`? Built: printed as is. (2) Along a real variable a real argument needs no cut
  guard (the path stays on the reals); `x^(3/2)` then keeps `x ≠ 0`, as the Lean theorem
  requires though the derivative exists at 0 — accept? (3) An exponent not an integer by its
  facts gets the guard even where its value is an integer (`x^y` at `y = 2`) — accept, or
  guard `y ∈ Integers ∨ ¬(x ∈ NonpositiveReals)`? (4) Lean: slit-plane and
  real-path forms of each derivative theorem, and an integer-power theorem without a branch
  hypothesis, so certificates can cite theorems whose hypotheses are exactly the guards.
- **Gröbner bases (proposed, 2026-12-17; see [Gröbner bases](groebner-bases.md)):** names to
  approve: `groebner_basis(polynomials, variables, order=, modulus=)` (SymPy's `groebner`;
  Mathematica's `GroebnerBasis`; the full name says what it returns), the method
  `e.reduce(polynomials, variables, order=, modulus=)` returning only the remainder (SymPy's
  `reduced` and `GroebnerBasis.reduce` return `(quotients, remainder)`, Mathematica's
  `PolynomialReduce` both: should Verin return both, or add `quotients=` later?), the method
  `e.is_in_ideal(polynomials, variables, modulus=)` (SymPy: `GroebnerBasis.contains`), the
  function `is_zero_dimensional(polynomials, variables, modulus=)` (SymPy's name); order names
  `"lexicographic"`, `"graded_lexicographic"`, `"graded_reverse_lexicographic"` (full words, the
  same `order=` parameter on every operation that has one), default lexicographic; `modulus=`
  (as SymPy's `modulus=`; `None` for the rationals). Certificate kinds `groebner_basis`,
  `polynomial_reduction`, `ideal_membership`; checker `buchberger_criterion`; claim kind
  `zero_dimensional`; Rust `MonomialOrder::GradedLexicographic`, `GroebnerCofactors`,
  `groebner_basis_with_cofactors`, `groebner_basis_modulo`, `reduce_modulo`. Questions:
  (1) output normalization over the rationals: primitive integer elements with a positive
  leading coefficient (Mathematica; SymPy over `ZZ`), or monic (the textbook reduced basis;
  SymPy over `QQ`)? Built: primitive. (2) Modulo `p`: balanced residues (SymPy) or `0..p`
  (Mathematica)? Built: balanced. (3) `variables` required, with every symbol listed: allow
  omitting it (all symbols in canonical order) and symbolic coefficients (`QQ(a)[x]`)? (4) Is
  the whole ring zero-dimensional? Built: no (dimension -1, as SymPy and Singular). (5)
  Multi-modular acceleration: a reconstructed basis can be checked to be a Gröbner basis
  containing the inputs, but `⟨G⟩ ⊆ ⟨F⟩` needs cofactors (costly) or a probabilistic
  argument (Arnold; Idrees–Pfister–Steidel are rigorous only for homogeneous ideals). Accept a
  probabilistic level for the fast path, or always verify with cofactors? (6) The operation
  checker for `groebner_basis` (no cofactors) can only reach `Inconclusive`; should the
  operation record cofactors whenever fast checks are on? (7) F4 next, or FGLM for
  lexicographic bases of zero-dimensional ideals (grevlex first, then convert)?


## Total functions and slots at construction (2026-12-17)

Built on the `construction-fixes` branch. Two user-visible changes, proposed:

1. *Registry property* `total` (a flag, name to approve): a function defined wherever its
   arguments are (Lean's `f : ℂ → ℂ`). The erasure check `D(t)` now recurses into such calls
   (citing the generic `Verin.Rules.applicationDomain`) instead of vetoing every call it did
   not know. Carried by `exp`, `sin`, `cos`, `sinh`, `cosh`, `arcsin`, `arccos`, `arsinh`,
   `arcosh`, `pi`, `E`, `abs`, `conjugate`, `real_part`, `imaginary_part`, and `sign`; not by
   `log`, `tan`, `tanh`, `arctan`, `artanh`, the two-coordinate `arctan`, or `phase`
   (`Verin.MustFail.logNotTotal`). Changed results: `exp(x)·exp(x)⁻¹` is `1` (was `exp(x)⁰`;
   `exp` is nonzero by its facts, so no guard), `sin(x)·sin(x)⁻¹` is `1  (sin(x) ≠ 0)`,
   `sin(x)⁰`, `π·π⁻¹` are `1`, `0·sin(x)` and `cosh(x) - cosh(x)` are `0`; the derivative of
   `exp(ⅈ(t² - π))^t` for real `t` loses its factor `exp((t² - π)·ⅈ)⁰`.
2. *Slots are finite complex scalars,* with the facts of a symbol without a declared domain,
   so a lambda body is canonical like any expression: `(#1 ↦ -1·2·#1)` holds `-2·#1` (it
   held the unmerged product `-1·2·#1`), `#1 - #1` is `0`, `#1·#1` is `#1²`, and
   `#1·#1⁻¹` is `1  (#1 ≠ 0)` with the guard inside the body. Consequence: a lambda over
   matrices or functions would need a declared parameter domain (none exists today; every
   lambda built so far is over complex numbers). Alternative: slots without facts, as before,
   leaving every reader of a body to cope with uncanonical products.

Built 2026-12-30: functions with known poles no longer veto `D(t)`. A property
(`defined_where_nonzero`) gives the value that must be nonzero, `cos(x)` for `tan(x)`,
`cosh(x)` for `tanh(x)`, and `1 ± x²` for `arctan(x)` and `artanh(x)`, so `0·tan(x)` is
`0  (cos(x) ≠ 0)`; `0·log(x)` is `0  (x ≠ 0)`. Each cites its domain theorem. Gamma is
known to be defined only at positive reals (no domain theorem yet); elsewhere its poles are
not the zeros of a simple value, and `u^a` with unknown `a` is defined where
`u ≠ 0 ∨ a = 0 ∨ 0 < re a`, so both still veto. The complex-part walk does not read the
property yet.
Decided 2026-12-30: `0·log(x)` is `0  (x ≠ 0)`; it is exact and follows the rule that a
dropped value leaves its condition.

## Integration (2026-12-17)

Built on the `integrate` branch; see [integration](integration.md#as-built-2026-12-17).
Names proposed:

- The operation `integrate(e, x, method=)`, with the methods `"auto"`, `"power_rule"`,
  `"hermite"` and `"risch"` (proposed for differential towers including their rational
  base; not a promise of a complete elementary decision procedure). Alternatives: `"rational"` for `"hermite"` (the method does Hermite reduction
  and the logarithmic part); `"polynomial"` for `"power_rule"`.
- The unevaluated integral `integral(f, x)`, a registered function with the
  `unevaluated_operation` flag, so `is_complete()` is false. Its derivative in `x` is `f`.
- The certificate kind `antiderivative` (payload `[f, x, F]`), checked by the existing
  `taylor_at_points` checker.
- Proposed `not_elementary` v1: an additional recorded certificate with claim `(f, x)`
  when an exact Liouville obstruction is available. Keep the return value `integral(f, x)`
  and its ordinary derivative certificate. An unsupported problem has **no** negative
  certificate. Should a future evidence query surface these two claims separately?
  [Witness formats and assumptions](integration.md#non-elementarity).

Decisions taken in the build, to confirm:

- *Depth of case splits:* 3 levels of `c = 0` specialization. Conditions that cannot be
  solved linearly for a parameter go into the generic branch as `c ≠ 0`, followed by
  `otherwise=integral(f, x)`.
- *Real parameters:* a quadratic residue polynomial over real parameters splits on the sign
  of its discriminant (`w² > 0` gives logarithms, otherwise arctangents).
- *Built since:* `derivativeIntegral` for an unevaluated integral, and
  `antiderivativeCertificate` and `antiderivativeLogAbs` on the guarded real or complex
  component. Rioboo now covers higher-degree residues over ℚ on the real path by exact
  algebraic projections. No new public method or option.
- *Not built:* residue polynomials of degree ≥ 3 over parameters (unevaluated), and the
  derivative of `integral(f, x)` in another variable.

## OpenSymbolicRules (2026-12-17, proposed)

Built on the `osr` branch; see [OpenSymbolicRules and Rubi](osr.md), whose
top lists the decisions in priority order (the Lean version mismatch first).
Names to approve:

1. `integrate(method="rubi")`: Rubi's rules certified in Lean in the
   variable's domain. Alternatives: `"rules"`, `"osr"`.
2. The crate `verin-osr` and its tool `verin-osr-rules` (`import`, `conformance`).
   *Approved 2026-12-19:* the tool name `verin-osr-rules`; the crate is
   published as `verin-osr` from 0.0.1.
3. The recipes `just osr-import CLONE [--check]` and `just osr-conformance
   SUITES...`.
4. `RuleTheorem` holding external theorem names (`OSR.…`), so certificates
   cite OSR's Lean theorems beside `Verin.Rules.…`; or a separate citation
   kind carrying the library and its pin.
5. `verin_rewriting::decide_condition` (the Rust name for how `where=` is
   decided, now public).
6. If an opt-in for uncertified rules is wanted: `settings(rules="certified" |
   "proved" | "unrefuted")`, and the citation `osr-unproved:<rule id>`.

## Units (2026-12-17)

Built on the `units` branch; see [units](units.md). The symrs units design (approved
2026-12-11) is followed; where Verin's approved designs differ, the Verin-consistent option was
built and the conflict is listed here for a decision.

Conflicts with the symrs design:

1. *Where the units bit lives.* symrs: unit atoms are kernel atoms with a flag bit in the
   kernel's child-flag pass. Verin: units never in the kernel; plug-ins register fact slots.
   Built: a `dimension` fact slot registered by `verin-units`. The slot alone cost unit-free
   work up to 16% (84 of 380 rows slower), so the kernel gained one generic contains bit,
   `HAS_SLOT_VALUE`: hooks run only on symbols and above slot values. The kernel still knows
   nothing about units. Question: is that kernel change acceptable?
2. *How a symbol carries its kind.* symrs: `quantity=` is a separate symbol property.
   Verin: a symbol is a value in its domain, and the symbol table keys identity on the
   domain. Built: the kind is the domain, `Quantities(kind, values)`; `domain=` with
   `quantity=` narrows the values. `units.mass` is the set of masses, and
   `units.mass.difference` is `Quantities(mass, Reals)`.
3. *Printing.* symrs: units print upright with a thin space, `3 kg·m/s²`. Verin: the one-line
   form must parse back (`Expression.parse(str(e)) == e`), and the approved text syntax for
   units is brackets, `3 [kg m/s^2]`. Built: the one-line form prints `3 [m·kg/s²]` (canonical
   factor order) and parses back; LaTeX keeps upright units.
4. *The error.* symrs: a "dimension error". Verin's error tree has no such leaf. Built:
   `InvalidArgument` with `parameter="dimension"` (a `UsageError`). Proposed: a
   `DimensionMismatch` leaf under `UsageError` (a kernel `ErrorKind` change, so not built).
5. *Where the checker lives.* Verin: checkers and certificate kinds live in `checking`. The
   `unit_conversion` checker needs the catalogue's scales, which `checking` cannot see.
   Built: the kind is registered by `checking`, the checker by `verin-units`. Question:
   do plug-ins own their checkers?

Decisions taken in the build, to confirm:

- *Undefined functions of quantities:* `f(t)` with `t` a time is allowed, and its value counts
  as dimensionless, so `f(t) + t` raises. Alternative: an "unknown dimension" that unifies with
  anything; better: functions declare a `quantity=` codomain.
- *Zero:* `3·kg - 3·kg` is the integer `0`, with no dimension; it fits every dimension.
- *Exponent range:* dimension exponents are exact twelfths within ±21, else an error.
- *Quantity symbols in conversions:* a mass `m` converted to grams is `1000·m/kg·g` (exact,
  but it shows the coherent unit). Alternative: leave symbols alone and convert only units.
- *Temperature differences:* `temperature_difference(celsius, 5)` is `5·K`; a symbol of kind
  `units.temperature.difference` is signed, but the values themselves carry no difference mark.
- *Unit factor order:* units print in canonical order (`m·kg/s²`, not the conventional
  `kg·m/s²`). Alternative: a printing-only conventional order (SI base order, then derived).

Names to approve (everything not approved in the symrs design):

- Operations: `unit(name)` (a free function: a string has no Verin value to call a method on),
  `quantity_kind(name)`, `unit_catalogue()` (for bindings that build the namespaces); Rust
  `verin_units::temperature_at` and `temperature_difference` behind the approved Python
  `.at(...)` and `.difference(...)`, `verin_units::dimension_of`, `Dimension`.
- Heads and registry names: `Unit(code)`, `Quantities(kind, values)`, the fact slot
  `dimension`, the property keys `unit_name` and `member_facts_from`, the certificate kind and
  checker `unit_conversion`.
- Kind names beyond the approved examples: `electric_current`, `amount_of_substance`,
  `luminous_intensity`, `solid_angle`, `force`, `pressure`, `power`, `electric_charge`,
  `electric_potential`, `capacitance`, `resistance`, `conductance`, `magnetic_flux`,
  `magnetic_flux_density`, `inductance`, `luminous_flux`, `illuminance`, `activity`,
  `absorbed_dose`, `equivalent_dose`, `catalytic_activity`, `area`, `volume`, `velocity`,
  `acceleration` (ISO 80000 names).
- Unit names that are not plain SI symbols: `ohm` (for Ω), `degree`, `arcminute`,
  `arcsecond`, `celsius`, `percent`, `cycle`; `L` for the litre (not `l`).
- Printing: `[m·kg/s²]` in the one-line form, `units.si.kg` in the code form, `\mathrm{kg}`
  in LaTeX.
- Python: `verin.units`, `verin.units.si`, the class `QuantityKind` with `.name`, `.set`, and
  `.difference`; `Symbol(..., quantity=)` takes a kind or its set; the kind text form
  `"mass.difference"` for `quantity_kind`.
- Kernel: the fact bit `HAS_SLOT_VALUE`.

## Solve: failures inside `Solution` (decided 2026-12-17)

Verin's `solve` keeps the symrs `Solution` value
(cases with conditions, solution sets, free unknowns, `is_complete`) but has
no `SolutionNotFound` exception and no `partial_result`. A region the solver
could not handle becomes an unsolved case whose answer is the unevaluated
`solve(...)` under that case's condition, and the solution's `is_complete()`
is false. This matches the integration decision (partial answers are values,
not exceptions). It reverses the symrs
`SolutionNotFound` design of 2026-12-10. Errors for invalid input (wrong
arguments, misspelled methods) stay errors.

## Solve, as built (2026-12-17)

Built on the `solve` branch; see [solving](solving.md). Every name below is a
**proposal**, with the reason for it.

- **Node heads:** `solution` (the value: `solution(equations, unknowns, cases)`)
  and the unevaluated `solve` (same name as the operation, like the unevaluated
  integral; the alternative `solutions` reads as a plural value).
- **Set heads (decided 2026-12-19):** `ImageSet` and `FiniteSet` are types;
  `union` is an operation. See [solving](solving.md#curves-and-image-sets).
- **Methods:** `"polynomial"` (one polynomial in one unknown) and `"inverse"`
  (inverting one function with every branch). The approved `"separable"` is
  separation of variables for ODEs, so it can't name these.
- **A method that doesn't apply leaves the equations unsolved** instead of
  raising (the symrs page says it raises; that predates the decision that
  unsolved regions are values). A misspelled method still raises.
- **Engine operations behind the Python accessors:** `solution_cases`,
  `solution_values`, `solution_unknowns`, `solution_set`, `solution_is_finite`,
  `solution_free_unknowns`, `solution_introduced_symbols`, `solution_general`,
  `solution_definedness`, and `when`. They are `Expression` methods in the
  generated code (the declarations have no `Solution` receiver type), so every
  expression shows them; the prefix keeps them from claiming general names like
  `is_finite` (a finite number). Alternative: a `Solution` receiver type in the
  declarations, which would let them drop the prefix.
- **Certificate kind** `solution_set` and **checker** `substitute_solutions`.
- **Introduced symbols** print as `_0` (`sin(x) = 0` gives `_0·π`, `_0 ∈ ℤ`):
  fresh symbols by index. Naming them (`n`, `k`, or `n₁`) needs a naming rule
  that can't collide with the user's symbols.
- **Undefined at a special parameter value gives an empty case** (`1/(a - 1)`
  in an equation, at `a = 1`, means the equation says nothing there, so
  nothing solves it); the alternative is to leave such values out of the case
  split as definedness.
- **Shape errors** are `InvalidArgument` until the approved
  `SolutionShapeError` exists in the kernel's error kinds.
- **`SolutionNotFound`** is still in the kernel's `ErrorKind`, Python's
  `verin.errors`, and [errors](errors.md), unused by `solve`. Proposal: remove
  it (kernel change, not made on this branch).
- **`is_complete`** is a method on every expression but a property on
  `Solution` (as the approved page says). Same name, two call styles.
- **`Expression.solve` in Python** takes `*unknowns` (approved) but the
  generated stub says `unknowns: list` (the declarations have no variadic
  parameter); the glue overrides it. Proposal: a variadic parameter kind in the
  declarations.

## Infinite values (built 2026-12-17; proposals for review)

Built from the approved design (numbers.md, "Infinities"); everything listed
here is unapproved. Details and the arithmetic table: [numbers](numbers.md).

- **Names (proposed):** the registered name `negative_infinity` of the `-∞`
  atom (users write `-infinity`; the name appears only when parsing it
  directly and in the C `verin_construct`); kernel `BuiltinFunction::Infinity`,
  `NegativeInfinity`, `ComplexInfinity` (identifiers 21-23) and the fact bit
  `FactBits::HAS_INFINITY`; Rust `verin_core_functions::infinite::{Infinite,
  infinite, value, contains_infinity}`; Python class `InfiniteValue` (in the
  approved tree; its place beside `Number` is as built); 41 Lean theorem names
  in `Verin.Rules.Infinities`, `Verin.Rules.InfiniteFunctions`, and
  `Verin.MustFail.Infinities`.
- **Printing (proposed):** `complex_infinity` prints by its name in the
  one-line form (a parseable word, no new character); LaTeX `\tilde{\infty}`.
  Alternative: a character such as `∞̃`, which would need a parser entry.
- **`v^0 = 1` for infinite `v` (decided provisionally).** Follows the empty
  product and `EReal`'s monoid power (`pow_zero`), as `0^0 = 1` does; limits
  must not read it as the indeterminate form `∞⁰`. Mathematica gives
  `Indeterminate`, SymPy `1`.
- **Undefined vs. staying as built (question).** The approved design raises
  `Undefined` for `∞ - ∞` and `0·∞`; built so. Verin has since preferred values
  over exceptions (solve's unsolved cases, "fewer exceptions are good"), and
  guards at construction. Should `∞ - ∞` stay an exception, or become a value
  (an unevaluated form, or a guard that is false)? An exception is what makes
  `x - x**2` at `x = ∞` fail loudly instead of carrying an undefined value; a
  limit is the separate operation that answers it.
- **Kept forms (question).** `ⅈ·∞`, `x·∞` (unknown sign), `x + ∞` (complex
  `x`), `log(-∞)`, `arcsin(∞)`, `(-∞)^(1/2)` stay as built: their limits are
  directed infinities Verin cannot name (Mathematica's `DirectedInfinity[z]`).
  Should Verin have directed infinities, collapse them to `complex_infinity`
  (the Riemann sphere's answer), or raise?
- **Oscillating limits (question).** `sin(∞)` raises `Undefined`. Mathematica
  and SymPy return the range `[-1, 1]` (`Interval`, `AccumBounds`); a range
  value would be a new kind.
- **Not built:** deciding comparisons (`x < infinity` for real `x`) waits for
  `always()`/`sometimes()` in Python; `real_part`, `imaginary_part`,
  `conjugate`, `sign`, and `phase` of infinities stay as built; `arsinh`,
  `arcosh` at `±∞`; `f(∞)` for a declared function is built as an application
  (its facts claim a finite value, harmless only because nothing reduces it);
  expansions at infinity are not checked by `taylor_coefficients`; the series
  node still stores `±∞` as a side code.

## Limits (2026-12-17)

Built on the `limits` branch; see [limits](limits.md). Followed from the
approved symrs page: `e.limit(variable, to, side="both")`, `to`/`side` by
keyword, sequence limits from an integer variable's domain, parameter cases,
"outcomes stay distinct", no interval values.

**Approved 2026-12-18: `NoLimit` is a value.** The previous exception
contract is superseded for limits, [sums](sum.md) and [products](product.md).
See [limits](limits.md#outcomes) for the evidence on the value. Removing the
unused kernel error variant is separate foundation work.

Names and choices to approve:

1. *Heads:* `limit(e, x, to)` / `limit(e, x, to, side)` for the unevaluated
   limit (same name as the operation, like `solve`; side `1` right, `-1`
   left, absent for both sides). A prettier print
   (`lim_{x→0⁺}`) is not built.
2. *`to=` vs `at=`:* the approved limit page says `to=`; `series_expansion`
   says `at=` for the point. Minimum surprise would use one name; `to`
   reads as "approaches" and `at` as "expanded at", so both are kept as
   approved. Keep both?
3. *`to` is required* (raises `InvalidArgument` naming `to`), as `up_to` is
   for expansions; the declarations have no required keyword-only kind, so
   it is an optional keyword that raises when absent.
4. *Complex variable, two sides:* a punctured complex neighborhood, so
   `(1/x).limit(x, to=0)` is `complex_infinity` for a complex `x` and
   `no_limit(..., one_sided_limits(-∞, ∞))` for a real one (the approved
   example declares `x` real). Equal real one-sided limits of a complex
   variable prove nothing (unevaluated).
5. *`complex_infinity` as an answer* when the modulus tends to infinity and
   the leading coefficient is not known real (`I/x` from the right), as
   the Riemann sphere's point at infinity; `±∞` only for a real direction.
6. *Conditions as piecewise answers:* a limit that holds under a cut
   condition on a symbolic point is `Piecewise((value, condition),
   otherwise=limit(...))` (`log(x)` at `a`).
7. *Case splits* only on real symbols (three branches, depth 3); complex
   parameters stay unevaluated. Should complex ones split on
   `real_part(a)` with directed infinities?
8. *Sequences:* a function limit that does not exist is never reported for
   an integer variable (unevaluated); integer variables at finite points
   raise.
9. *Certificate kind* `limit` (payload `[expression, variable, to, side,
   result]`) and the proposed checker `limit_leading_terms`: analytic
   quotients by jets at finite points and rational functions at `±∞`
   (`verin_proved`, or `numerically_checked` for values only boxes reach);
   Gruntz and log-series answers are `unsupported` (see
   [limits](limits.md#certification)).
10. *Lean rule names* cited by the steps (`limitContinuous`,
   `limitLeadingTerm`, `limitTwoSided`, `limitOscillation`, `limitGruntz`,
   `gruntzRewrite`, `limitEventuallyNonzero`, `limitCases`), none proved
   yet.
11. *Not built:* multivariable limits (paths), limits at `complex_infinity`,
   squeeze (`sin(x)/x` at `∞`), special functions (`gamma`, `binomial`), the
   `.suggestions` from the symrs page.
12. *Signs of constants by enclosures in the engine* (`limit/enclosure.rs`):
   Gruntz needs the sign of constants such as `log 5 − log 3`; the engine
   now reads it from guaranteed enclosures (the functions' own hooks, ball
   arithmetic), only when the ball excludes zero. Numeric, but never a
   guess: a sign is proved or the step is undecided. Should this move to a
   shared place (a kernel or `verin-numeric` "sign of a constant") so
   solving and simplification decide the same way? `sign(log(5) − log(3))`
   itself still stays unevaluated at construction.
13. *`log u` is defined where `u ≠ 0`* (core-functions `guards::preserve`):
   erasing a subtree now accepts `log` of an argument whose facts say it is
   nonzero, so `log(3)⁰` and `log(3)·log(3)⁻¹` are `1` (they were kept,
   which stopped Gruntz's rewrite). Calls containing `ⅈ` or `π` are still
   never erased (`exp(ⅈ)⁰` stays), a separate gap.


## Parallelism (2026-12-17, proposed)

See [parallelism](parallelism.md).

**Decided 2026-12-17:**

- *Default `threads`:* 2 everywhere:
  Python, Rust, C, the test runner, and `just bench`
  (`verin_execution::DEFAULT_THREADS`). For now: revisit (performance cores
  for Python?) once parallel paths have been exercised.
- *Technical:* a per-process thread budget with the caller working too,
  `std` only (no rayon); the smallest position wins in "first success"
  searches; the `Run` is the one source of `threads` (a nested
  `with_settings` changes neither threads nor limits); `just bench --threads N`
  with CPU time and parallel efficiency.

Still open, most important first:

1. *Persistent pool:* helpers are scoped threads started per call, since a
   persistent thread cannot run jobs that borrow the caller's stack in safe
   Rust. A persistent pool needs one audited `unsafe` block (lifetime
   erasure, as inside rayon and crossbeam). Recommended: decide after
   quiet-machine measurements of thread start against real workloads.
2. *Environment variable* `VERIN_THREADS` (proposed name) to override the
   default.
3. *Kernel change (lands alone):* `Ctx::map_in_order(items, |task, index, item| ...)`
   (proposed Rust name) with task contexts forked from the caller, and the
   `Recorder` trait's `task()` and `append()` (proposed names) so steps merge
   in input order. Recommended before any expression-level parallel site.
5. *"First success" searches:* the smallest position wins (what the
   sequential loop returns), later candidates run speculatively and are
   cancelled. Recommended; "fastest wins" breaks the approved rule.
6. *`just bench --threads N`* (proposed flag): wall time, CPU time,
   instructions, cycles, and parallel efficiency per workload; the default
   stays 1. CPU time needs `verin-test-counters` to expose user and system
   time (it reads them already).
7. *`settings(threads=...)` inside an engine call:* today a nested scope
   changes `Settings.threads` but not `Run::threads()`. Make the `Run` the
   one source (read at the binding boundary), or derive a `Run` in
   `with_settings`. Recommended: the first.
8. *Where first:* multi-modular linear algebra (rank, inverse, solve after
   the determinant), then large polynomial products (`expand`), then Brown's
   gcd in batches. All three need no kernel change.

## Simplify (2026-12-17)

Built on the `simplify` branch; see [simplify](simplify.md). Decisions in priority order:

1. **Default method name: `"auto"` or `"all"`?** symrs approved `"all"`
   (2026-12-09); Verin's later convention (integration, 2026-12-17) is
   `method="auto"` by default. *Recommendation:* `"auto"`, with `method`
   absent meaning the same, and no `"all"` (one name per concept). Built
   that way. Separate question because it reverses an approved symrs name.
2. **`rational` cancels with a guard.** symrs's `"rational"` refused to
   cancel unless every denominator was known positive (no hole filling).
   Verin's construction keeps lost definedness as a guard (`x/x` is
   `1  (x ≠ 0)`), so simplify cancels and keeps the hole: `(x² − 1)/(x − 1)`
   gives `x + 1  (x ≠ 1)`. *Recommendation:* follow Verin (built). Separate
   question because it reverses an approved symrs behavior.
3. **`method` and `method_exclude` types.** Declared as an optional list of
   names (a single string also accepted by the engine); Rust
   `Option<Vec<String>>`. *Recommendation:* keep; the declarations cannot
   express "one name or a list" with a default yet.
4. **New family `terms`** (collect terms with a common factor).
   *Recommendation:* approve the name; symrs had no collecting method in
   `simplify`.
5. **Budget (decided 2026-12-18):** no public work unit or default numeric
   work bound for `simplify`. The common operation budget limits time and
   memory only. Removing the existing simplifier-specific work bound is
   separate from the shared call limit change.
6. **Rust names:** `verin_simplification::{simplify_with_report, Options,
   Strategy, Report, SimplifyStep, size}`, `Report.budget_exhausted`,
   `Report.work`, `Report.budget`; theorem names `Verin.Rules.simplify*`.
   in input order. Needed before any expression-level parallel site.
4. *Rust names (proposed):* `ThreadBudget` (`process`, `new`, `limit`,
   `available`, `map_in_order`, `first_in_order`), `first_in_order`,
   `Run::child`, `DEFAULT_THREADS`.

## Values outside a symbol's domain (2026-12-31, question)

Substitution and function application put any value in the place of a symbol or
a parameter, and construct the result. What was simplified before, using what
the symbol is, is not reconsidered:

- A matrix for a scalar symbol: `A*x` is stored as `x*A`, so `x = B` gives
  `B*A`.
- An infinite value: `(z ↦ z - z)(∞)` is 0, as the body already is, while
  `∞ - ∞` raises `Undefined`.
- A value a declared domain excludes: for positive `x`, `abs(x)` is `x`, so
  `x = -1` gives -1.

*Options:* (a) refuse a value known to be outside the symbol's domain, and add
the membership as a condition where it is not known; (b) refuse only matrices,
whose product does not commute; (c) leave it, and say that substitution is
structural. *Recommendation:* (a) for substitution, with a symbol without a
declared domain standing for a finite scalar. It needs an exception for
parameters that are meant to take infinite values, such as the bound of
`a ↦ integral over [0, a]`: those would declare the extended reals.

## Work limits instead of time limits (2026-12-31, proposed)

Some attempts are bounded by time even in a run without limits, so a slow or
busy machine gives up where another does not:

| Where | Limit | When it runs out |
|---|---|---|
| Symbolic inverse, solve, and reduction (`linear-algebra/operations/inverse.rs`) | 2 s | the operation stops, for lack of time |
| gcd with algebraic coefficients (`algebra/operations/gcd.rs`) | 2 s | the operation stops, for lack of time |
| Splitting a denominator into linear factors (`integration/rational/linear_poles.rs`) | 100 ms | another method, and so perhaps another form of the answer |
| Compact radicals (`simplification/engine/search.rs`) | 750 ms | another form of the answer |

The last two break the rule that a result depends only on the input. A time
limit also runs while a stepped computation waits for its user: an inverse looked
at step by step stops two seconds after it began. Nothing counts work today. *Proposal:* `Run::within_checks(n)`, a run that is also
stopped at its `n`-th call of `check` (one shared atomic counter, read only
where such a limit is set, so that other runs pay one branch). Long loops call
`check` at regular points already, so the count follows the work, and it is
the same on every machine for work on one thread. Where the work is split among
threads, each task gets its own share of the limit, by its position. The
counts replacing the times above have to be measured, at the sizes where the
attempts now succeed.

## Matrix entry domain (provisional 2026-12-18)

Revisit whether `entry_domain=` should remain on the matrix value. The
current design uses `Matrix(rows, entry_domain=R)` and
`Matrix(M, entry_domain=R)`, not a per-operation option. See
[matrices](expressions-and-types.md#matrices).

## Identities with an unevaluated integral or sum (2026-12-31)

The checker of algebraic identities treats the parts that it does not read
as finite numbers, so it must know that they are. An unevaluated
`integral(...)`, `sum(...)`, or `limit(...)` may be infinite, and
`(x + 1)·a − a = x·a` is then false. *For now:* such an identity is refused
(`Unsupported`), also where the integral or sum is harmless. The identity
itself may be true, and only its proof is missing.

*How to admit harmless ones again (not built):* such a part counts as finite
if one of these holds.

- The step that built it carries a fact that it converges (a sum) or that
  its integrand is integrable (a definite integral).
- It is an indefinite integral, and its integrand is continuous on the
  stated domain. Then an antiderivative exists there, and its values are
  finite.

To settle before building it:

- The fact must be checked, not only recorded: otherwise the producer
  decides what the checker trusts. A certificate has to carry it, so that
  it survives saving and Lean replay.
- The fact holds under conditions, such as `abs(x) < 1`. The identity is then
  proved only with these as premises or as guards of the result.
- An indefinite integral is fixed only up to a constant. Two occurrences of
  the same expression must stand for the same antiderivative, as they do in
  the identity above.
- A limit has no such fact yet, and stays refused.

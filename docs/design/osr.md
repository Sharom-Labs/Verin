# OpenSymbolicRules (OSR) and Rubi

Proposed 2026-12-17. The fractional-power direction is approved; non-integer
exponents use OSR's extension `fractional_powers/1`. Built on the `osr`
branch: the crate `verin-osr` (reading OSR v1 files, the reference rewriter,
the pinned Rubi rules) and `integrate(method="rubi")` in `verin-integration`.

OpenSymbolicRules publishes symbolic rewrite rules as data, each with a Lean 4
proof against Mathlib per domain (ℝ and ℂ). Its Integration rule set is Rubi
(Rule-based integration, 4.17.3.0 and a later maintenance revision) restated
in OSR's v1 fragment: 4,096 rules, of which Lean certifies 1,800 over ℝ and
419 over ℂ. Verin's certification page already says "Rubi builds on
OpenSymbolicRules"; this page says how.

## Decisions in priority order

Each is one question; the recommendation comes first, then why.

1. **The Lean version mismatch** (Verin: Lean v4.36.0 and Mathlib `fc4f59e`;
   OSR: Lean v4.35.0 and Mathlib `56a0058`). *Recommendation:* ask the OSR project whether OSR can follow Verin's pin, or both follow
   Mathlib's tagged releases on a shared cadence. Until then, OSR citations
   are recorded but never reach `lean_certified`. *Why:* one Lean environment
   is the only arrangement in which "Lean's kernel only" stays true for a
   result that cites both libraries; the alternatives (below) either trust a
   statement copied across two kernels or rebuild 81 MB of proofs against a
   Mathlib they were not written for. See [the Lean versions](#the-lean-versions).
2. **Shipping the rule data.** *Recommendation:* keep what is built: vendor a
   compact extract (3.0 MB, the 1,803 rules certified in some domain) pinned
   by the OSR commit and the source file's SHA-256, with the MIT notices in
   `crates/osr/data/NOTICE.md`; `just osr-import CLONE` rewrites it from a
   local clone, `--check` compares. *Why:* local-first, no network, reviewable
   diffs when OSR changes; fetching at build time needs the network, and a
   runtime path to a clone makes Rubi missing by default.
3. **How `method="auto"` uses Rubi.** *Recommendation:* algorithms first
   (power rule, Hermite and Rothstein–Trager, Risch), then Rubi for the parts
   they leave unevaluated, with Rubi's residual integrals going back to the
   algorithms. *Why:* the algorithms are decision procedures with complete
   case splits and exact certificates; Rubi's certified subset is partial
   (most basic table rules such as `∫ exp`, `∫ cos` are absent from the
   proved set) and refuses undecided conditions. Measured on Rubi's own test
   problems: see [coverage](#coverage). In the current implementation, `auto` tries Rubi on the terms the algorithms
   leave unevaluated and keeps only a complete answer.
4. **Undecided conditions.** Settled by the approved complete case splits
   and built on `osr-2`: an undecided `u ≠ 0` on the parameters splits the
   integral (see [case splits](#case-splits-on-undecided-conditions)); `∫ (a +
   b x)⁵` is `Piecewise((x·a⁵, b = 0), otherwise=(b·x + a)⁶/(6·b))`. Other
   undecided conditions (signs, integrality, `or`) still refuse the rule.
5. **Rubi's optional arguments (`a_.`).** *Recommendation:* keep what is
   built: a rule variable that sits directly in a sum may be absent (0), in a
   product absent (1), and an exponent absent (1). *Why:* any instantiation of
   a rule's variables is an instance of its Lean theorem, so defaults are
   sound; without them `∫ x dx` does not match `x^m` and `∫ sin(x)` does not
   match `sin(c + d x)`, and the proved set integrates almost nothing. It is
   wider than Rubi (which defaults only its optional wildcards) and than OSR
   v1 (which matches only literally). Narrowing to Rubi's optional wildcards
   needs OSR to export them (today they are only in a finding's prose).
6. **Rules that are not certified.** *Recommendation:* certified rules only,
   no opt-in yet. Refuted rules never, by any option. If an opt-in is wanted
   later, name it once for every rule-based method (see the proposal under
   [domains](#domains-which-rules-for-which-variable)). *Why:* every answer is
   still checked by differentiation, so an unproved rule cannot produce a
   wrong answer silently, but it can produce an answer that is valid on a
   smaller region than its guard claims.
7. **Names** (see [open questions](open-questions.md#opensymbolicrules-2026-12-17-proposed)):
   `method="rubi"`; `RuleTheorem` holding external theorem names (`OSR.…`);
   the crate `verin-osr`; `just osr-import` and `just osr-conformance`.
8. **Conformance in the gate.** *Recommendation:* not in the gate (the suites
   live in the OSR clone, 75 MB for Integration); run `just
   osr-conformance` when the pinned data or the reader changes, and vendor
   the four small suites (algebra, calculus, logic, trigonometry; 640 kB,
   MIT) into slow-tier tests if you want them always run.

## Loading rule files

### The adapter layer

`crates/osr/src/format/` is the only code that knows OSR's file formats. OSR
v1 is a pilot (`osr_format` `1.0.0-alpha.1`); when it changes, this module
changes and nothing else does.

- **`json.rs`, `openmath.rs`, `ruleset.rs`** read a rule set
  (`<ruleset>.osr.json`). There is no generic JSON Schema validator (it would
  be a new dependency); the reader enforces the schema's constraints in typed
  code instead: every object rejects keys the schema does not allow
  (`additionalProperties: false`), required keys, constants (`orientation
  forward`, `applicability defined_pattern`, the encoding and CD base),
  enumerations, and the patterns of ids, variable names, digests, and
  toolchains. So a format change fails loudly at the first unknown key.
  The schema checked is `schemas/v1/ruleset.schema.json` of
  OpenSymbolicRules/Specification at `6a16693` (SHA-256 `9a370c83…`).
- **Consumer rules (V1-C-001)** on top of the schema: another `osr_format`
  is refused, even a later `1.x` (the pilot promises no compatibility);
  every expression is in the fragment (`OMS`, `OMV`, 64-bit `OMI`, `OMA` with
  a symbol applicant, `OMBIND` with a symbol binder and at least one variable,
  and residual integrals); floats, strings, attributions, and larger integers
  are refused, never rounded (`serde_json` would read a larger integer as a
  float); every symbol a rule uses is in the symbol table (V1-E-003); every
  variable is declared, the replacement's variables occur in the pattern, and
  the pattern is not a bare variable (V1-R-002); independence constraints name
  pattern variables (V1-R-005b); residual integrals occur only in the
  replacement of an antiderivative rule (V1-E-002b); a certified record is
  proved with reviewed or formally related symbols, an unproved one carries
  no theorem, axioms are within `propext`, `Classical.choice`, and
  `Quot.sound` (V1-V-002, -003, -006); profiles reference existing rules once.
- **`compact.rs`** is Verin's own notation for the fields Verin uses (ids,
  priorities, variables, independence, pattern, replacement, conditions,
  records), a tenth of the JSON's size: `arith1#times($a,arith1#power($x,-1))`,
  `fns1#lambda[$x](…)`, `(calculus1#int(…))($g)` for a residual integral.
  Descriptions, findings, provenance, and registry justifications stay in the
  source file, which the pin identifies.

### Pinned data

`crates/osr/data/integration/integration.osr.txt` holds the rules of the
OSR-Lean export `integration.osr.json` certified in some domain (1,862 of
4,155), in profile order. Its header records the repository, commit, path,
the file's SHA-256, the OSR build (source digest, Lean toolchain, Mathlib
revision, generator), and the selection. `just osr-import CHECKOUT --export
DIR` writes it from the files `just export` wrote at the checkout's clean
HEAD (the import reads the JSON, checks it, writes the compact form, and
reads it back to compare); `--check` fails when the export and the data
differ. No network is used. The same command pins
`integration.fractional_powers.txt`: the certified proofs of the extension
`fractional_powers/1` (`integration.fractional_powers.json`, checked
against the same build's rules), one line per rule and domain. Rubi uses
them for non-integer exponents ([below](#fractional-powers)). The data is
compiled into the binary (`include_str!`). The build script indexes it
(`crates/osr/build.rs`, `data/scan.rs`: each rule's byte range, the domains
it is certified in, its pattern's symbols, whether a rule variable may hold
`x`), and a rule is read and compiled only the first time an integrand could
match it, so no process pays for the whole file (it was 40 ms in release to
read it all; the index costs nothing at run time).

`crates/osr/data/trigonometry/` and `crates/osr/data/algebra/` similarly
pin the certified Trigonometry and Algebra rules (13 and 24). Use
`just osr-import CLONE --ruleset trigonometry` or `--ruleset algebra`
(with `--check` to verify the pin). See [simplify](simplify.md#opensymbolicrules-search-moves)
for their domain and independent-evidence requirements.

## Errata

The Integration repository's `editions/rubi-4.17.3.0/errata.json` corrects
the **v0.1** edition (the Mathematica-derived rules). Verin does not load
v0.1: its rules have no proofs and use Rubi's predicates (`PosQ`, `EqQ` by
`Simplify`, …), which have no exact semantics. The v1 file is generated from
Lean (V1-P-002), and corrections reach it as their own rules (`corrected`,
`strengthened`, `generalized` variants, V1-R-005e to -g) with their own
proofs; the refuted originals stay in the file with their counterexamples
and are never applied. So there is nothing to apply. If Verin ever loads v0.1
(it should not for computation), the errata must be matched by revision,
file, local rule id, and payload digest, as the edition's notes say.

## Terms and Verin expressions

### Heads

| OpenMath (OSR v1) | Verin | Agreement (registry definedness) |
|---|---|---|
| `arith1#plus`, `times` (binary, left-nested) | `add`, `multiply` (n-ary) | everywhere |
| `arith1#power(b, k)` | `b^k` | OSR reads only integer `k` (and `b ≠ 0` when `k < 0`); Verin's integer powers are the same (`0^0 = 1` in both) |
| `arith1#root(t, 2)` | `sqrt(t)` = `t^(1/2)` | ℝ: `t ≥ 0`; ℂ: off the negative reals (`OSR.FnC.sqrt`, provisional) |
| `transc1#ln` | `log` | ℝ: `x > 0` (`Real.log`); ℂ: `z ≠ 0` (`Complex.log`, same principal branch) |
| `exp`, `sin`, `cos`, `tan` | the built-ins | everywhere (`tan`: `cos ≠ 0`) |
| `sec`, `csc`, `cot`, `sech`, `csch`, `coth` | Verin's spellings: `cos^-1`, `sin^-1`, `cos·sin^-1`, … | where the denominator is nonzero |
| `arcsin`, `arccos`, `arctan`, `sinh`, `cosh`, `tanh` | same names | ℝ: on the registry's domains (`arcsin` on `[-1, 1]`) |
| `arcsinh`, `arccosh`, `arctanh` | `arsinh`, `arcosh`, `artanh` | ℝ: `arcosh` on `x ≥ 1`, `artanh` on `(-1, 1)` |
| `arith1#abs` (ℝ only) | `abs` | everywhere on ℝ |
| `nums1#pi` | `pi` | constant |
| `relation1#neq`, `eq`, `gt`, `geq`, `logic1#or`, `set1#in(·, setname1#Z)` | `≠`, `=`, `>`, `≥`, `or`, `∈ Integers` | conditions only |

The mapping is exact on the region a rule speaks about: OSR's rules hold
where the pattern is defined in the registry's sense (V1-R-004), and there
each Lean function and Verin's function agree (Lean's junk values, such as
`Real.log (-x) = log x`, lie outside that region). Outside it, Verin's
functions keep their own (complex) values and the rule says nothing; the
answer's guards then come from its own derivative (below).

Rules whose terms use a symbol outside this table are not used (none in the
pinned data).

### Fractional powers

OSR's extension `fractional_powers/1` gives the same rule data a second
reading in which `arith1#power` has every exponent. V1-E-005 is unchanged,
and so are the v1 records: a v1 proof on `defined_pattern` gives **no**
information at a fractional binding. A rule's statement under the extension
is `CRule.HoldsF`: the v1 statement with these values and this definedness.

| `arith1#power(u, p)` | Meaning | Defined (`DefinedF`) |
|---|---|---|
| ℝ | `Real.rpow u p` | `u > 0`, or `u ≠ 0` and `p` an integer |
| ℂ | principal `Complex.cpow u p` | `u` off the cut (`¬(u ∈ NonpositiveReals)`), or `u ≠ 0` and `p` an integer |
| either, `p` a closed integer `k` | as in v1 | as in v1: `k ≥ 0`, or `u ≠ 0` |

This includes symbolic exponents. Over ℝ the match still needs real
parameters. A negative base is **not** assigned Mathlib's totalized real
value. `region` turns `DefinedF` into guards: a literal integer exponent
keeps v1's guard, a variable exponent Verin knows to be an integer needs
`u ≠ 0`, and any other exponent `u > 0` over ℝ or off the cut over ℂ. A
guard proved false refuses the match; an unknown guard travels with the
answer. For example `∫ √(2+3x) dx` gives `2(2+3x)^(3/2)/9` where
`2+3x > 0` over ℝ, or off the cut over ℂ. This is a local primitive, not a
claim to cover the largest possible domain. A pure integer match keeps v1's
guards and citation.

The adapter `crates/integration/src/rubi/fractional.rs` takes the certified
proofs from the pinned `integration.fractional_powers.txt` by rule id and
domain (38 rules over ℝ, 21 over ℂ). No family-wide permission follows from
proving one recurrence. `accept` requires a named proof for an extended
instance; refuted records are excluded. The order-free 1.1.3.4 #27–#29 rules
hold only for integer exponents; their `integer_order_free` variants, which
add `n ∈ ℤ`, carry the extension proofs but stay out of the search
(`outside_search`): they completed no sampled problem and one recurrence
spent the whole time budget. One proof is Verin's own, not
OSR's: the complex logarithm recurrence (`rubi_3_1_2_r5`) at `p = 1`, whose
residual is just the power and whose logarithm's argument must also avoid the
cut. It is an independent proof of a specialization of an **unproved** complex
record, and it alone keeps the cut guard on every variable power. Conditional
identities use `HasDerivAt` of each residual primitive at the substitution
point. For example r83 changes coordinate to `c*x` without distributing a
fractional power over a product. The identity scale is skipped.

OSR's own must-fail tests (and `Verin.MustFail.Rubi`) check why a negative
real base, zero for a symbolic exponent, and the complex cut cannot simply be
admitted. See the [proof queue](osr-proof-queue.md) for priorities and
measurements. A citation identifies a rule proof; the **answer** still
needs independent differentiation. No proof of matching, residual search,
or whole-answer Lean replay is implied.

### Pattern variables, binders, and independence

- The pattern is `int(λx. F)`; its bound variable `x` is the integration
  variable (V1-E-002a). Every other variable is a rule variable.
- **Independence** (`independent`, Rubi's `FreeQ`, V1-R-005b) is checked on
  the match: the part bound to `v` must not mention the integration variable.
  Variables without a constraint may depend on it.
- **No `Module`-style locals** exist in v1: Rubi's `With[{…}]` and `Module`
  locals are outside the fragment, so rules that need them were not migrated
  (the report lists 532 such source rules with reasons). If a later format
  adds them, a local becomes a fresh symbol (`Ctx::fresh_symbol`), never a
  workspace name.
- **Unbound symbols.** Eight Rubi rules use the package symbol `u` unbound
  (Integration issue 15). They are v0.1 matters: in v1 every variable of a
  replacement or condition must occur in the pattern (V1-R-002), and the
  reader refuses a rule that breaks this.

### Predicates

All of Rubi's predicates reach v1 as six condition forms plus `independent`.
In the 1,800 rules certified over ℝ: `≠` 2,511 times, `>` 1,418, `=` 1,305,
`∈ ℤ` 1,284, `or` 501, `≥` 87. Their semantics (V1-R-005): both operands
defined, then the relation of their values; `or` holds when one side holds.
Over ℂ, `>` and `≥` are provisional (`OSR.Registry.complexGt`), so rules with
them are not certified there.

- The **reference engine** decides a condition only when it is closed:
  integers with `+`, `-`, `×`, `÷`, unary minus, and integer powers, by exact
  rational arithmetic (V1-R-005d). Anything else is undecided and the rule is
  not applied. Verin's reference engine computes in 128-bit fractions and
  treats an overflow as undecided (the safe direction).
- **Rubi in Verin** builds the condition with the match substituted and
  decides it as a rule's `where=` is decided (`decide_condition`): by the
  `always` operation when registered, otherwise from facts. Only `True` fires.
  This decides more than closed arithmetic (`a > 0` for a positive symbol),
  soundly; for Lean replay each decided condition becomes a hypothesis to
  discharge (`norm_num` for numbers, the symbol's domain facts otherwise).

## The engine

### The reference strategy (conformance)

`verin_osr::reference` implements V1-T-002 exactly, on OSR terms: rules in
profile order, the root first, then arguments left to right, then a
binding's body; one rewrite per step; syntactic matching (a repeated variable
matches equal terms, integers by value, a pattern binder binds the input's
bound variable); refuted rules never; only certified rules; conditional rules
only for calculus heads, with conditions decided as above; no rule with
residual integrals (the reference does not rewrite inside them, V1-R-005c).

### Rubi in Verin: `integrate(method="rubi")`

The reference strategy is the contract for conformance, not a way to
integrate: 1,657 of the 1,800 rules certified over ℝ reduce to residual
integrals, which the reference never applies. Verin's Rubi engine
(`crates/integration/src/rubi/`) therefore differs in five ways, each sound
because every match is an instance of the rule's theorem:

1. **Matching modulo associativity and commutativity**, against Verin's
   canonical forms. OSR patterns are compiled once per process (no workspace
   handles): sums and products flattened with their numeric part split off
   (`-3x` matches `-b·x` with `b = 3`), reciprocal spellings respelled
   (`sec u` as `(cos u)^-1`), integer powers of products distributed, and
   Rubi's defaults (decision 5). A missing product factor can also be an
   integer power with exponent zero or base one; these instances are tried
   after the factors actually present. **Every candidate match is confirmed** by
   rebuilding the pattern instance through construction and comparing it with
   the integrand node: the matcher can only miss matches, never accept a
   wrong one.
2. **Checks per match:** independence; over ℝ every bound part provably real;
   every exponent of a pattern power provably an integer for OSR v1, or
   a separate Verin proof under the extension above; every condition
   decided or covered by the parameter split below.
3. **Residual integrals are integrated** (V1-R-005c requires an engine to
   continue inside them before applying such a rule): first by Rubi, then by
   Verin's algorithms. A substitution that leaves a rational function is
   tried by the rational algorithm first, in the new coordinate. The
   antiderivative and its guards are evaluated at the residual's argument. A rule whose residual integral stays unsolved is
   not used (the next match, then the next rule, is tried). The rule's
   theorem holds for *every* antiderivative of the residual integrands, so
   who finds them does not matter. Only if the whole search completes
   nothing does it run again with the algorithms' changes of coordinates
   (what `auto` tries last: radicals of linear fractional functions
   rationalized, with a case split where the chart's determinant may
   vanish, two radicals of linear functions merged into one, Euler
   coordinates, affine parts, pullbacks) also filling residuals. Rubi reaches these integrals through substitution rules
   with local variables (`With`), which OSR v1 cannot state. Every chain
   found without them keeps its answer and its cost.
4. **Linearity first:** sums term by term, factors free of the variable
   pulled out (Verin's own steps, checked like the rest). Over ℝ, a
   non-integer power of a product, of a power, or of a sum with a repeated
   factor over the rationals then splits, as in Rubi's piecewise constant
   extraction: `B^p` with `B = c · Π Qᵢ^kᵢ` (`c`, `kᵢ`, and `p` free of `x`,
   each `Qᵢ` real) is `R · Π Qᵢ^(kᵢ p)`, and the ratio `R` is constant on
   every interval where each `Qᵢ ≠ 0`: with principal powers,
   `log B − Σ kᵢ log Qᵢ = log c + 2πi n`, where the integer `n` can change
   only where some `Qᵢ` changes sign. The split integrand is integrated by
   the rules, then the algorithms; a complete answer is `R` times it,
   guarded by `Qᵢ ≠ 0`. Otherwise the integrand goes on as written. This
   reaches `(c (a + b x)³)^(1/2)`, `(a sinh⁴ x)^(3/2)`, and
   `(a² + 2abx + b²x²)^(5/2)`, which no rule matches as written.
5. **The theorem's region becomes guards.** A rule holds only where its
   pattern is defined (registry definedness: `ln u` needs `u > 0` over ℝ and
   `u ≠ 0` over ℂ, `√u` needs `u > 0` over ℝ, `tan u` needs `cos u ≠ 0`,
   negative integer powers a nonzero base, …, with strict bounds because
   "defined near the point" asks for an open set). Verin's functions are
   defined on more, so each step's answer is guarded by these conditions
   (proved ones dropped; one proved false refuses the rule). Without this,
   `∫ 1/(x log x)` over real `x` gave `log|log x|` unguarded, which is not
   real for `x < 0`: the checker refuted it on Rubi's test problems (Apostol
   #64), the one refutation in the first coverage run. Now the answer is
   `log|log x|  (x > 0, …)`.

**Which rules are tried.** Before a rule is read, the index checks that the
functions its pattern calls occur in the integrand. If every pattern
variable is constrained to be independent of `x`, the pattern must also
explicitly call every function that the integrand calls on arguments
mentioning `x`. For example, a closed pattern can match `∫ exp(x²)` only
if it calls `exp` and no other function.

The search starts with the rules as written. An individual root rule gets
at most one eighth of the rule-application budget so it cannot starve other
root rules. Whatever the first pass solves keeps its answer and its cost.
For integer powers the first pass gets at most one quarter of the rule
applications; if it gives no complete answer the search can try again with
missing neutral factors, keeping completed subproblems and dropping
remembered refusals and partial answers. All passes share the same
allowances (2,000 rule applications, or 300 in `auto`, and a separate work
allowance for matching attempts and algorithm fallbacks). Each pattern match
has at most 4,096 visits. The search checks the caller's cancellation token
and limits; it does not start a fresh run. An integrand met again inside its
own residual integrals cannot start another rule search.

Rubi runs its goals depth-first on a heap agenda. A goal suspends when it
needs an integral for a residual, a summand, or a parameter case. The agenda
runs that child and resumes the parent to combine the result. Matching still
uses bounded native recursion within one pattern, but the matcher returns
before any child goal runs. Thus the depth setting bounds search work, not
worker stack use.

Within a run, the integration variable and domain are fixed. A constructed
integrand, its guards, the set of parameter premises already tested by
ancestor rules, and case depth identify a subproblem. Construction gives the
same key to associative products and to equivalent integer powers; if a
cancellation needs a guard, that guard stays part of the subproblem. No
fractional powers are distributed to normalize a key. Completed results
replay their citations when reused, and cut-off failures are not memoized
as refusals. After a substitution, a residual that is rational in the new
coordinate goes to the ordinary algorithms first. The residual's guards are
evaluated at its argument along with its primitive. The final answer also gets the guards its derivative needs
(`with_derivative_guards`, as every method).

A real region known to be empty refuses the candidate. In particular,
`1 − u² > 0` is incompatible with `u ≥ 1` or `u ≤ −1`; the incompatible
guards cannot turn a held integral into a complete answer.

### Case splits on undecided conditions

A condition `u ≠ 0` on the parameters (free of `x`) that Verin can neither
prove nor refute does not stop the rule. Its generic path carries `u ≠ 0`
into residual searches, which need not split on the same condition again.
The premise does not carry over to a branch where a parameter is replaced.
The points where `u = 0` get their own branches, found by solving `u = 0` for a
parameter `p` in which `u` is linear (`u = k·p + r`, read off the terms of
`u`): the integrand with `p = -r/k` is integrated again (by Rubi, else the
algorithms, else unevaluated). When `k` is not a number, the points where
`k = 0` come first, the same way, so the substitution never divides by zero.
Branches are tried in order, so each value holds wherever its condition
does. A `u` linear in no parameter keeps the answer under `u ≠ 0` with the
unevaluated integral as the otherwise branch. Depth: three nested splits,
as the algorithms (`DEEPEST_CASE`). Example: `∫ 1/√(a + b x + c x²)` needs
`b² − 4ac ≠ 0`, so the branches are `c = 0`, then `a = b²/(4c)`, then the
generic answer.

Sign conditions are not split: in the certified rules every `>` or `≥` bounds
an exponent (`p > 0`, `m > 1`). Splitting a symbolic exponent’s sign
would not end.

### Termination

OSR proves the reference strategy terminates for its profile
(`OSR.Calculus.rewrite_result`: no rule applies to a rule's result) only
because it never enters residual integrals. With recursion, Rubi's
termination is Rubi's design plus Verin's budgets and loop check, never a
proof; a budget hit means no answer by Rubi, never a wrong one.

## Domains: which rules for which variable

| Variable | Rules used | Rule variables must be |
|---|---|---|
| real (`Reals` or narrower) | certified over ℝ (1,800) | provably real |
| complex (Verin's default) | certified over ℂ (419) | any |

- **Refuted** rules (2,296 over ℝ, 1,821 over ℂ) are never used: Lean proves
  them false in that domain (most are Rubi's `log(x)` where only `log|x|` is a
  real antiderivative, or branch-cut failures over ℂ).
- **Proved but not certified** over ℂ (381: a provisional symbol mapping such
  as `arctan`) and **unproved** (1,468 over ℂ) do not supply OSR citations. The
  Verin extension requires its own proof even for proved v1 records.
- **Proposal for an opt-in** (not built; decision 6): one name for every
  rule-based method, such as `settings(rules="certified" | "proved" |
  "unrefuted")`. A step using a rule below `certified` would cite
  `osr-unproved:<rule id>` instead of a theorem; certificates with such a
  citation can never reach `lean_certified`, and the answer still needs the
  differentiation check.

## Certification

### What is recorded

`integrate` records the `antiderivative` claim `[f, x, F]` for every
method. With `method="rubi"`, its `cites` gain the Lean theorem of every OSR
rule applied (in order of first use, each once), such as
`OSR.Integration.power_real` or `OSR.IntegrationRec300.rubi33r1Nondeg_complex`.
For supported real matches the payload also records the rule, environment,
and residual integrals as witnesses for replay. An `OSR.` citation cannot
raise evidence in Verin's regular Lean project.

### What certifies the answer today

The existing checker: differentiate `F` and compare with `f`, exactly where it
can (`verin_proved`), else at sample points (`numerically_checked`). This is
independent of the rules: a rule bug, a matcher bug, or a mapping bug would
have to agree with the derivative checker to pass.

### What OSR citations add

- **Step-level proofs where differentiation-back is hard.** The checker can
  decide `F′ = f` exactly only for rational functions, logarithms, and a few
  radicals; `∫ sin(d x)` or anything with `arcsin` stays `numerically_checked`.
  Each OSR step is a Lean theorem whatever functions it involves, so a Rubi
  answer can be proved in Lean without deciding a transcendental identity.
- **The region.** A theorem states where it holds: wherever the pattern is
  defined near the point. That is the part of the answer Lean can vouch for.

### Lean replay of a Rubi answer

1. **Citation check:** each cited theorem exists in OSR's Lean project at the
   pinned commit, its type is `OSR.Calculus.CRule.Holds <rule> <domain>` (or
   `CRule.HoldsF` for a proof under `fractional_powers/1`) for the rule as
   exported (the exporter checks this too, V1-V-002), and its
   axioms are the accepted three. Cached by theorem and OSR commit.
2. **Instantiation:** per step, instantiate the statement at Verin's match:
   `env` maps each rule variable to the bound value (a real or complex term),
   and OSR's `eval`/`Defined` unfold to that term (`simp` with OSR's `eval`
   lemmas); the definedness hypothesis becomes the guard of the step's region.
   Each decided condition becomes a hypothesis discharged by `norm_num` or by
   domain facts.
3. **Composition:** linearity (`HasDerivAt.add`, `.const_mul`), residual
   integrals evaluated at `g` (`HasDerivAt.comp`; OSR's `AntiderivSubstHolds`
   already quantifies over every antiderivative), and Verin's construction
   rewrites (`Verin.Rules.*`, as the rewrite-chain replay does).
4. **The claim:** `F′ = f` on the intersection of the steps' regions. Where
   Verin's guard claims more, the certificate must say which part Lean
   proves; the rest keeps the checker's level. For example, the principal
   `log(x)` of negative real `x` is complex. A proof about `Real.log` on
   the positive ray cannot upgrade that claim on the negative ray.

The [opt-in Lake project](../../lean-osr/README.md) now implements this
replay for the supported real fragment. It pins the local OSR revision,
checks the exported real theorem and its axioms, and uses the match only
as a witness. Lean instantiates `CRule.Holds` (or `CRule.HoldsF`, unfolding
the extension's `evalF` and `DefinedF`), checks the conditions and
local definedness, verifies the residual derivatives (at their actual
substitution points), and checks the construction equalities against the
original integrand and returned primitive. The cached verdict depends on
the bridge, Verin's Lean library, and the pinned OSR revision.

The whole proof must establish the rule regions from the answer's domain;
it cannot add a premise and still upgrade the result. For example, where
Verin's principal logarithm may have complex values, a theorem for only
its positive real branch is reported separately. Complex rules, piecewise
answers and terms outside the real printer still use Verin's checker.

### The Lean versions

| Option | Cost | Trust | Verdict |
|---|---|---|---|
| **A. OSR moves to Verin's pin** (or both follow Mathlib's tagged releases) | coordinate with OSR, then rebuild | one kernel | **recommended** |
| B. Build OSR at its own pin as a second Lean project; check citations there; vendor OSR's semantic core (`Expr`, `eval`, `Defined`, `CRule.Holds`) into Verin's project so the statements also exist at 4.36; compose with the OSR statements as hypotheses | a second Mathlib build (hours of CPU, about 5 GB; or Mathlib's cache, which needs the network), and a text check that the two cores are identical | two kernels plus a textual bridge: not "Lean's kernel only" | interim at best; would need its own evidence label |
| C. Vendor OSR's proofs into Verin's project and build them at 4.36 | 81 MB of Lean source; proofs may break on a newer Mathlib; every OSR update is a port | one kernel | only for a small, used subset |
| D. Verin moves to OSR's pin | Verin's library and the replay proofs move back a version | one kernel | no: OSR would pin Verin's toolchain |

Option A now works against the local OSR fork at Verin's Lean pin. The
regular gate does not build or publish it.

## `method="rubi"` and `method="auto"`

- `method="rubi"` (built): linearity, then Rubi's certified rules; residual
  integrals by Rubi, then by the algorithms. If a profile pass fails at
  the top level, try [bounded changes of coordinates](integration.md#rubi-completion-2026-12-18)
  and check all their residuals. Anything else stays
  unevaluated; no partial Rubi steps are kept.
- `method="auto"` (built on `osr-2`; decision 3): the algorithms, then Rubi
  on the terms they leave unevaluated, keeping Rubi's answer only when it is
  complete; its citations join the certificate. For a single unresolved term,
  `auto` tries the bounded real radical methods before Rubi unless the term
  has a direct rule shape. Rubi's residuals and case branches do not recurse
  through `auto`. After the remainder's own changes of coordinates fail or
  leave a partial answer, Rubi can run once more with those methods
  available to fill its residuals. When the rational algorithm leaves a
  case of the whole input unevaluated (a condition no parameter solves),
  Rubi runs on the input as `method="rubi"` would, and a complete answer
  replaces the partial one. A
  blanket Rubi-first order
  would change existing
  answers and certificates and lose case splits.

## Conformance

`just osr-conformance SUITES...` runs OSR's Conformance suites (each
`<suite>.cases.json` with its own rule set; digests must agree) against
`verin_osr::reference`: a case passes when the result, the trace of rule ids,
and normality equal the case's (V1-T-005). At Conformance `70349ef`:

| Suite | Cases | Applying a rule | Passed |
|---|---:|---:|---:|
| algebra | 56 | 24 | 56 |
| calculus | 67 | 59 | 67 |
| integration | 5,681 | 8 | 5,681 |
| logic | 150 | 110 | 150 |
| trigonometry | 84 | 33 | 84 |

The integration suite applies a rule in only 8 cases, because the reference
does not apply rules with residual integrals. Verin's Rubi engine is outside
V1-T-005's claim (V1-T-005 allows other strategies), so it is tested by its
own contract tests and by Rubi's test problems.

## Coverage

Measured 2026-12-17 on every 20th of Rubi's 67,683 test problems that
convert to Verin's syntax (3,384), real `x` and real parameters, 2 s per
problem (the ignored test `coverage_on_rubi_problems`, with
`VERIN_RUBI_PROBLEMS` and `VERIN_RUBI_SECONDS`). "Before" is the first
build (osr); "after" adds case splits on undecided `≠ 0` conditions, `auto`'s
Rubi fallback, remembered sub-integrals, and `sec(u)^n` matching
`cos(u)^(-n)`:

| | Before | After |
|---|---:|---:|
| `method="rubi"` complete | 138 (4.1%) | 205 (6.1%) |
| `method="auto"` complete | 223 (6.6%) | 320 (9.5%) |
| Rubi complete where `auto` is not | 28 | 9 |
| Either | 251 (7.4%) | 329 (9.7%) |
| Out of time (2 s) | 83 | 92 |
| Refuted by the checker | 0 | 0 |
| Rubi answers `verin_proved` / `numerically_checked` / inconclusive | 103 / 34 / 1 | 97 / 107 / 1 |

No problem either method completed before is lost; 10 that failed quickly
before now run out of time in the larger case-split searches. More answers are only
numerically checked because a Piecewise answer's branches are checked at
points rather than proved. Rubi answers take 3.4 ms at the median, 0.9 s at
most.

Rubi's `E^u` converts to Verin's `E^u`. Verin kept that apart from
`exp(u)` at first, and neither Rubi's rules (they say `exp`) nor the
algorithms integrated it. Since 2026-12-17 `E^u` constructs `exp(u)`
([elementary rules](elementary-function-rules.md)), and the same sample gives
212 Rubi and 337 `auto` complete (345 either). Two problems without `E` ran
past the 2 s limit in that run (0.9 s and 1.8 s before): timing noise.

**Why the rest fail** (the 3,171 problems `method="rubi"` leaves incomplete
with `E^u` read as `exp(u)`, by the first reason the search met):

| Reason | Problems |
|---|---:|
| Exponents not integers: outside the v1 fragment (V1-E-005) | 1,348 (42.5%) |
| No certified rule matches (a missing rule; matching gaps fixed where ours) | 771 (24.3%) |
| Half-integer powers (`√` outside `arith1#root`) | 416 (13.1%) |
| A condition stays undecided (`= 0` tests mostly; `∈ ℤ`; disjunctions) | 249 (7.9%) |
| Symbolic exponents (must be integers in v1) | 151 (4.8%) |
| Out of time (2 s) | 92 (2.9%) |
| A rule matched; its residual integral was not found | 83 (2.6%) |
| Other non-integer powers | 58 (1.8%) |
| Only uncertified (counterexampled) rules match | 2 |
| Step budget or loop check | 1 |

So 62% was the integer restriction (fractional and symbolic exponents)
before the Verin extension. Undecided `= 0` conditions (a rule's special
case, `b c − a d = 0`) are not split: the generic rule follows and covers
them as its own guard. Sign conditions are not split either: in the
v1-certified rules `>` and `≥` only bound exponents.

**SymPy items before the extension:** `test_issue_10847_slow` now
completes with `auto` (proved by differentiation) and is a workload
(`transcendental::issue_10847`): 1,887× faster than symrs and 28,000×
faster than SymPy in instructions. The 22 `rubi:*` items (Charlwood,
Bondarenko, Bronstein: chosen to defeat integrators, Rubi included) and the
radical and symbolic-quadratic SymPy benchmarks stay unevaluated. With case
splits, `∫ 1/√(a + b x + c x²)` now answers the generic case but leaves the
`c = 0` and `a = b²/(4c)` branches as integrals: their `∫ 1/√(linear)` has
no rule in the certified set (the linear `√` rules are fractional powers),
and the algorithms don't do it either. `∫ (d + e x)/√(quadratic)` and
`∫ 1/(quadratic)^(5/2)` need fractional powers. The numeric
`∫ 1/√(3x² + 2x + 1)` works.

### After the Verin extension

See the [measured coverage and rankings](osr-proof-queue.md). In the
symbolic inverse square root above, the `c = 0` branch now splits at
`b = 0` and solves both branches. Since 2026-12-19 the zero-discriminant
branch is complete too: its radicand `(2cx + b)²/(4c)` has a repeated
factor, which splits off a locally constant ratio. SymPy `test_heurisch_issue_26930` now has a workload for its
indefinite integral, checked by exact differentiation.

### OSR-Lean data and `fractional_powers/1` (2026-12-19)

The same 3,384-problem sample, 2 s each, before and after pinning the
OSR-Lean export (1,862 rules; 59 more than before) and taking non-integer
powers from the extension's records (38 real rules instead of 13):

| | Before | After |
|---|---:|---:|
| `method="rubi"` complete | 533 (15.8%) | 539 (15.9%) |
| `method="auto"` complete | 786 (23.2%) | 787 (23.3%) |
| Either | 821 (24.3%) | 824 (24.3%) |
| Refuted by the checker | 0 | 0 |

Rubi gains nine problems and loses three, all in 1.2.1.3: #1114 and #1214
because the new rule `release4173_1_2_1_2_r68_hermite` blocks the route that
solved them, and #2315 now needs 5.6 s instead of 36 ms. The integer
order-free variants of 1.1.3.4 #27-#29 completed no sampled problem and one
recurrence spent the whole time budget (1.1.2.4 #405: 9 s, against 40 ms by
another route), so the search leaves them out. Most extension hits still need
a residual the search cannot find.

Two later changes recover those three without losing any other problem:
- A case branch now takes the algorithms' complete answer over a rule's
  partial one.
- Parameter fractions now cancel before they multiply (Henrici).

Separately, `auto`'s Rubi search on an input nothing else solved now gets
the budget of `method="rubi"`. At `dbcac6fd` the sample gives 548 Rubi and
793 `auto` complete (833 either). The remaining misses, by cause, are in
[Rubi misses by cause](rubi-misses-2026-12-19.md).

### Residual agenda depth

On the same 3,384 Rubi problems, a release build of the heap agenda ran both
methods on each row with a shared two-second limit. `VERIN_RUBI_DEPTH` sets
the depth in `coverage_on_rubi_problems`; `unbounded` removes only the
depth cap, not the application, work, matching, or time limits.

| Depth | Rubi complete | Auto complete | Either complete | Rows timed out | Wall time |
|---|---:|---:|---:|---:|---:|
| 8 | 264 | 354 | 375 | 86 | 218.3 s |
| 64 | 266 | 354 | 377 | 84 | 215.3 s |
| Unbounded | 266 | 354 | 377 | 86 | 220.9 s |

**Default: 64.** It gained three completed rows and lost one to the time
limit compared with 8. Removing the cap completed no further rows. None
of the runs had a checker refutation. The timings include checking and
are single-run observations, not a speedup claim.

## As built (2026-12-17)

- `crates/osr`: `term` (the fragment as data), `model` (rule sets, records),
  `format` (the adapter: JSON reader with the schema's checks, compact
  notation), `reference` (the reference strategy and closed-condition
  decision), `conformance` (running a suite), `data` (the pinned Rubi rules:
  an index built at compile time, each rule read on first use), and the `verin-osr-rules` tool (`import`,
  `conformance`). Depends only on `serde_json` (already in the workspace).
- `crates/integration/src/rubi`: `pattern` (compiling OSR patterns for
  Verin's forms), `matching` (AC matching with defaults, by continuation),
  `build` (OSR terms to Verin expressions, conditions included), `region`
  (the theorems' regions as guards), `fractional` (Verin proof mapping),
  `survey` (match reporting and coverage settings), `cases` (splits on
  undecided `u ≠ 0`), `power_factors` (locally constant factors split off
  non-integer powers), `agenda` (schedules residual and other child goals),
  `mod` (the engine, the rule prefilter, budgets, remembered
  sub-integrals, citations).
- `verin-rewriting` exports `decide_condition` (how `where=` is decided).
- Supported real chains have [opt-in Lean replay](#lean-replay-of-a-rubi-answer),
  including checked residuals; complex and piecewise replay remain missing.
  The opt-in for uncertified rules is only a proposal. The other rule sets
  (Algebra, Trigonometry, Calculus, Logic) have reference conformance but
  are not wired into Verin `simplify` and `derivative`.

# Construction and conditions

## Build-time facts (approved 2026-12-16)

Facts (domain, ring, dimension, and other registered facts) are computed once,
when a node is constructed. Construction rules may read them cheaply:
`sqrt(t**2)` is `t` for a positive `t`. There is no deduction engine at
construction.

**As built (2026-12-17): rules are functions of their arguments.** A
construction rule's outcome may depend only on the function, the arguments'
structure, and their facts (stored, or assumed in a scope); never on settings
or other state. The kernel relies on it: once constructing `f(a, b)` returns
the node `f(a, b)` unchanged with no condition required, the node is settled,
and later constructions of exactly those arguments return it after one lookup
(not inside an assumed-facts scope). While recording, only calls whose
construction is also known to cite no theorem are skipped this way (a
skipped construction records no step); the first recorded construction of a
settled call runs in full and finds out.

**As built (2026-12-17): adding to a settled call.** When a construction's
arguments are one settled call's arguments with at most four others merged
in (`s + t` for a long sum `s`), the kernel tells the rule where the others
went (`Construction::added_to_settled`), and a rule may answer with final
arguments it would keep (`RuleOutcome::Canonical`) instead of asking for a
rebuild. The Add rule uses both: because the settled sum's terms are already
kept, only the groups the added terms join can change, so it collects just
those, with the full rule's code and order, and its result, guards, and
recorded step are the full rule's. Not inside an assumed-facts scope, and
only when the arguments are fully sorted. Measurements and the equivalence
argument: `docs/measurements/2026-12-17-long-sums.md`.

## Guards

Construction may cancel, but keeps any lost definedness as a condition
attached to the value: `x/x` is `1  (x ≠ 0)`. Guards float up through
arithmetic and function application, stop at binders that bind the variable
they mention, and stay on their branch inside piecewise values. Exact division
by zero raises; a guard proved false raises `Undefined`. There is no `nan`.

A rule does not have to remember this. When a strict function's rule changes
a call, the kernel hands the arguments and the outcome to one registered
comparison (`KeepDefinedness`, in `core-functions`). It reads the conditions
under which the parts missing from the outcome were defined and attaches
them; when it cannot read them (`gamma_function(y)`, an unknown function), the
rule does not apply and the call stays. A rule whose outcome is defined part by part
where the input was (`|u^r| = |u|^r`) says so with
`RuleOutcome::ReplaceMatched`. Most arguments need no comparison: each node's
facts say whether some part of it may be undefined (`FactBits::HAS_PARTIAL`,
set where the node is built and passed on to every ancestor), and the kernel
compares only when an argument has that bit. Addition, multiplication, and powers run too
often for a second look and keep the conditions themselves; they say so with
`FunctionProperties::keeps_definedness`. Functions that hold their arguments,
keep the arguments' guards, or bind symbols are not strict and are exempt.

## Assumptions (approved 2026-12-16)

- There is no `assume=` keyword anywhere and no `with assuming():` scope.
- `e.assume(condition)` attaches the condition as a guard, chainably.
  Operations read attached conditions as facts, and results keep them.
- `.assume` immediately applies the cheap construction-level rewrites the fact
  enables, so a fact declared up front and one assumed later give the same
  result. `refine()` is gone.
- `e.assume(condition, refine=True)` also applies targeted heavier rewrites:
  only on parts that mention the newly constrained symbols, and only rules whose
  side conditions the fact can decide. It respects every limit, has a lazy
  form, and is cached. Values keep a short log of facts attached since they
  were last simplified, so `simplify` applies these targeted rewrites first.
- `.assume` raises when the condition contradicts what the value carries (a
  proved empty domain). `e.allows(condition)` is its dry run: `True`, `False`,
  or `Unknown`, taking `e`'s own guards into account.
- Conditions on symbols absent from the expression are allowed and stay
  attached. Conditions the domains already prove are dropped.
- `guarded()` is gone: `.assume` is the one way to attach a guard.

**As built (2026-12-17): how guards feed facts.** Stored facts never depend
on conditions: a node's facts are computed once and hold wherever it is
defined, so `t >= 0` cannot be written onto `t`. Instead:

1. `e.assume(c)` (in `verin-conditions`) splits `e`'s guards and `c` into
   conjuncts. New conjuncts the domains already prove are dropped; old guards
   the new conjuncts prove are dropped too (`x ≠ 0` once `x > 0` is attached).
   Only the new conjuncts, which always stay, serve as proof, so two guards
   can never justify dropping each other.
2. Each conjunct is read as facts about the expressions it mentions, using
   sufficient conditions only: `a ≠ 0` (nonzero), `a = b` (`a` has `b`'s facts
   and the reverse), orders (a finite value compared with a real one is real,
   under Mathlib's `ComplexOrder` and under order-on-reals alike; signs pass
   through the order, so `x > y` with `y` positive makes `x` positive), and
   `element(a, S)` (the domain-facts hook's reading of `S`). Facts are closed
   under their implications (`ℕ ⊆ ℤ ⊆ ℚ ⊆ ℝ ⊆ ℂ`, nonzero and nonnegative is
   positive, a finite signed value is real). A contradiction with the stored
   facts or the other conjuncts raises `Undefined` naming the condition.
3. The kernel's scoped view, `ctx.with_assumed_facts(facts, body)`, makes
   `ctx.facts` answer with stored facts joined with the assumed ones, and
   recomputes (with each function's facts rule, memoized per scope) the facts
   of every call above an assumed expression. Inside it, every part of the
   value that mentions an assumed expression is rebuilt bottom up through
   construction, so the rules read exactly the facts a declared domain would
   give. Functions that hold their arguments (`hold`, `tuple`, and the
   binders `for_all`, `exists`) are not entered. Everything interned in the
   scope stores unconditional facts, pending values forced there are computed
   without it, and symbols defined there get their domain's facts only.
4. All remaining conjuncts are attached as guards.

So `sqrt(t**2).assume(t >= 0)` is `t  (t ≥ 0)`, exactly the `t` that
`Symbol("t", domain=NonnegativeReals)` gives. Declared domains reach facts
through one kernel hook the sets crate registers
(`RegistryBuilder::domain_facts`); the kernel never looks inside sets.

**Status (2026-12-18).** `assume` is cacheable and has `refine=False`
by default. `e.assume(c, refine=True)` additionally replaces constrained
finite scalar subexpressions equated to exact literals and reduces
`sqrt(t**2)` to `-t` for a finite nonpositive `t`. For example,
`(x + 1).assume(x.equal_to(3), refine=True)` gives 4 guarded by `x = 3`.
The original expression is unchanged. Old guards provide context, not a
request to refine unrelated parts. Rebuilding respects holds, binders,
short-circuit conditions and ordered piecewise branches. In particular a
reciprocal on an excluded branch is not evaluated.

**Conditions inside connectives.** `And`, `Or`, and `Implies` read their
operands from the left and stop at one that decides the value. So only the
first operand's conditions are conditions of the whole; a later operand keeps
its own. With `a ⟨c⟩` for `a` under the condition `c`:

| Written | Built |
|---|---|
| `a ⟨c⟩ ∧ b` | `(a ∧ b) ⟨c⟩` |
| `a ∧ b ⟨c⟩` | `a ∧ b ⟨c⟩` (the same for `∨` and `⇒`) |
| `a ∧ (b ∧ e) ⟨c⟩` | `a ∧ b ⟨c⟩ ∧ e` |
| `1` if `a ∧ b ⟨c⟩`, else `2`, where `a` and `c` are false | `2` |
| `1` if `a ∧ b ⟨c⟩`, else `2`, where `a` holds and `c` is false | undefined |

Assuming such a conjunction uses the conditions inside it, too.

The canonical guard list doubles as the immutable work list for `simplify`:
it runs targeted refinement before its ordinary passes. This can revisit a
retained guard on a later uncached simplification; it does not mark a shared
expression as simplified for all its users. Pending calls capture settings;
`e.assume.lazy(c, refine=True).evaluate()` runs the same operation. Rust has
`ctx.lazy().assume` and C has `verin_assume_lazy` and `verin_evaluate`.
These are the assumption forms, not general Python tracing or stepping.

Whether a guard on one operand should immediately rebuild *other* operands
is an [open question](open-questions.md). No ambient facts are installed.

## Deciding conditions (approved 2026-12-16)

- `c.always()`: true for every allowed value. `False` means a counterexample
  exists; it never means "couldn't decide".
- `c.sometimes()`: true for at least one allowed value.
- Both return `True`, `False`, or `Unknown`; `Unknown` raises in a boolean
  context, so an undecided question can't take the `else` branch.
- "Never" is `not c.sometimes()`. Note that `not c.always()` means "false for
  at least one value".
- Where an expression is undefined, the condition is only asked where it is
  defined: `(x/x).equal_to(1).always()` is `True`.
- **`bool(condition)` raises**, uniformly, with a message pointing to
  `.always()` and `.sometimes()`. This may be revisited with real users.
- A Python `bool` passed where a condition is expected raises a teaching error
  (usually a mistaken `==` instead of `.equal_to(...)`).

**Status (2026-12-18).** `always`, `sometimes` and `allows` are generated
in Rust, Python and C from the conditions declarations. They return `Truth`,
Python booleans or `Unknown`, and `verin_truth` respectively. Test
`answer is Unknown` in Python before using a possibly undecided answer as a
boolean. `allows` tries the restriction without changing the target and also
requires a witness to be in the target's defined domain.

- Uniform facts and contradictions can establish `always() == True` or
  `sometimes() == False`. The engine uses exact comparisons, signs,
  membership, logical connectives, retained guards and rational bounds.
  Sign facts propagate through chains without depending on conjunct order.
  A cycle of real order constraints is contradictory if it contains a
  strict inequality; a cycle of weak inequalities may hold at equality.
  Negating an inequality by reversing it requires real operands. For small
  exact affine comparisons in one declared real symbol, the engine compares
  bounds in the symbol's own coordinate. This handles different affine forms
  on either side, reverses the relation for negative scale, and preserves open
  bounds. A separate exact interval pass uses bounds from guards and declared
  intervals, together with scoped sign facts. It encloses sums, products and
  small positive integer powers of finite real expressions in several symbols.
  It preserves endpoint openness when justified and can use finite lower or
  upper bounds even when the other end is unbounded. Overlapping enclosures
  establish nothing, and this pass does not generally track correlations.
- The opposite answers require a witness or counterexample, not just lack of
  a proof. The bounded search tries exact rationals for up to four symbols,
  checks each declared domain and every guard at the same point, and
  rejects poles. Affine cuts also seed exact interior witness candidates, but
  do not replace these checks. Missing such a point is inconclusive. General quantifier
  elimination and arbitrary function evaluation are not assumed.
- For example `(x > 0).always()` is false (take 0), while
  `(x > 0).sometimes()` is true (take 1) for a default symbol. A parameter
  region cannot be discarded just because its condition is not universal.
- There is no independent predicate checker. Evidence for these decisions
  is `unsupported` (`inconclusive` for `Unknown`); a stronger requested
  minimum raises `InsufficientEvidence` with the reason. Restriction still
  uses the existing checker, not a new proof rule.

## Holding evaluation (approved 2026-12-16)

- `hold(x)` marks a piece as "don't combine me": `hold(x) + x` stays `x + x`,
  while other parts still combine. Holds never bubble up.
- A held piece prints transparently.
- `hold` is mathematically the identity function (Lean's `id`), so every
  answer stays correct; holding only changes form.
- Holds survive every operation except `.evaluate()`, which removes them all.
  `e.substitute_exact({hold(x): x})` releases one.
- `Expression.parse(text, hold=True)` keeps a whole typed expression as written.

**Status:** `hold(x)` is available directly in Python (including `repr` round
trips), as `ctx.hold` in Rust and `verin_hold` in C, generated from one
declaration. Parsing and `substitute_exact` can make and release individual
holds. `e.evaluate()` in Python, `ctx.evaluate(e)` in Rust and `verin_evaluate`
in C observe pending operations and release holds throughout the result,
rebuilding enclosing expressions and their guards under the usual rules.

## Describing a value (approved 2026-12-16)

`e.describe()` describes the value as it is now: what it is, its domain and
facts, its guards, and its evidence level. This matches the approved
`describe()` on sequences and operators. History comes from recording (see
[certification](certification.md)).


**Status.** The shared Rust, Python and C operation returns the value and its
current kind, known domain and facts, outer guards, and any incomplete parts.
It labels the absence of attached evidence without judging a separate
operation report or granting a proof claim.

## Sibling rewrites (approved 2026-12-19)

When construction lifts a guard from one argument, it applies the cheap construction-level
rewrites the guard enables to sibling arguments that lack it, so
`sqrt(t**2).assume(t >= 0) + sqrt(t**2)` and `(sqrt(t**2) + sqrt(t**2)).assume(t >= 0)`
both give `2*t  (t ≥ 0)`. Sound because the guard already covers the result; it stops
where guards stop (binders, piecewise branches). Only cheap rules: `refine=True` rewrites
stay in `.simplify()`. Efficiency: guard detection is the existing per-argument check, so
unguarded construction pays nothing; only siblings mentioning the constrained symbols are
rebuilt; a guarded value is marked as already rewritten under its guards and a workspace
cache maps (conditions, expression) to the result, so building a sum term by term stays
linear. A per-node symbol fingerprint is added only if measurements show the mention walk
matters. Lands only with a paired benchmark showing nothing slower.

## Reasons and counterexamples (approved 2026-12-19)

`always()`, `sometimes()`, and `.allows()` return only `True`, `False`, or `Unknown`.
There is no per-query report API: reasons and counterexamples are available only through
recording. Chosen to keep the surface small; an opt-in `.always.report()` was considered.


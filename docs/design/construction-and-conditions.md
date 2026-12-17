# Construction and conditions

## Build-time facts (approved 2026-12-16)

Facts (domain, ring, dimension, and other registered facts) are computed once,
when a node is constructed. Construction rules may read them cheaply:
`sqrt(t**2)` is `t` for a positive `t`. There is no deduction engine at
construction.

## Guards

Construction may cancel, but keeps any lost definedness as a condition
attached to the value: `x/x` is `1  (x ≠ 0)`. Guards float up through
arithmetic and function application, stop at binders that bind the variable
they mention, and stay on their branch inside piecewise values. Exact division
by zero raises; a guard proved false raises `Undefined`. There is no `nan`.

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

## Holding evaluation (approved 2026-12-16)

- `hold(x)` marks a piece as "don't combine me": `hold(x) + x` stays `x + x`,
  while other parts still combine. Holds never bubble up.
- A held piece prints transparently.
- `hold` is mathematically the identity function (Lean's `id`), so every
  answer stays correct; holding only changes form.
- Holds survive every operation except `.evaluate()`, which removes them all.
  `e.substitute_exact({hold(x): x})` releases one.
- `Expression.parse(text, hold=True)` keeps a whole typed expression as written.

## Describing a value (approved 2026-12-16)

`e.describe()` describes the value as it is now: what it is, its domain and
facts, its guards, and its evidence level. This matches the approved
`describe()` on sequences and operators. History comes from recording (see
[certification](certification.md)).

# Rewriting

Approved 2026-12-16 (revising the 2026-12-10 design).

## Rules

```python
a, b = pattern_variables("a b")
split_log = Rule(log(a * b), becomes=log(a) + log(b), where=(a > 0) & (b > 0))
e.replace_matching(split_log)
```

- `Rule(pattern, becomes=..., where=...)`; `replace_matching(pattern,
  becomes=...)` uses the same keyword. A list of rules is a rule set, tried in
  order.
- **Rules are pure Expressions:** cached, saved, printed, and translatable to
  Lean. `rule.as_equation()` gives the conditional equation "for all
  placeholders, if `where` holds, then pattern = replacement". It states what
  the rule would mean; it doesn't assert that it is true. Applying an unproved
  user rule makes the result's claim conditional on the rule.
- Rules are equal up to renaming their placeholders.
- `replace_matching` has a lazy form whose steps are the applied rewrites.

## Pattern variables

- Pattern variables are bound by their rule or pattern, like a lambda's
  parameter. They are never registered in the workspace's names, so
  `PatternVariable("a")` and `Symbol("a")` coexist.
- Inside one rule, a name ties all occurrences together; two different
  placeholders with one name in a rule raise.
- `domain=` works as on `Symbol`: the placeholder matches pieces provably in
  that set, and carries the fact inside the rule. The default is `Complexes`.
- `matches=` restricts by kind or head, such as `matches=Matrix`.
- A placeholder used twice in a pattern matches only identical pieces.

## Conditions in `where=`

- Equality is `a.equal_to(b)`. A rule fires only when its condition is proved:
  `.always()` is `True`. `Unknown` never fires.
- `where=a == b` raises a teaching error, because Python compares the
  placeholders immediately.

## Deferred operations on placeholders

Any operation applied to an expression containing a placeholder is recorded
rather than run, and evaluated after the match binds the placeholder:

```python
Rule(exp(a), becomes=exp(a.expand()), where=a.degree(x) <= 3)
```

- Everything that doesn't depend on a placeholder is evaluated at once.
  Construction rewrites valid for every value in the placeholder's domain
  (`a - a` is `0`) still apply.
- The generator emits this behavior for every declared operation, using a
  "contains a pattern variable" build-time fact.
- Operations on `PatternVariable` itself return deferred Expressions (a
  property of the class). On compound expressions containing a placeholder,
  operations that return Expressions defer, and operations that return plain
  Python values raise with a suggestion.
- A computation in the pattern side raises.

## Python code

Rules and patterns take only expressions; there are no Python callables in
`becomes=`, `where=`, or `matches=`. Python code enters Verin only through
named functions:

- `Function.from_table({...})`: a function defined by a table; pure.
- `Function.from_python(name, fn)`: must be named; results that depend on it
  are not written to the disk cache unless it is declared deterministic;
  saving records its name, and it is registered again after loading; never
  sent to Lean.

## As built (2026-12-17, `verin-rewriting`)

Not approved design; how the approved design is realized, and proposals
awaiting approval (marked).

- **Representation.** A placeholder is `pattern_variable(name, domain,
  matches, default)`, with absent constraints as `tuple()`. Expressions have
  no text node, so a free placeholder's name is an integer encoding of its
  UTF-8 bytes: no workspace name is registered. Its facts are its domain's,
  plus `HAS_PATTERN_VARIABLE`. A rule is `rule(lambda(n, tuple(pattern,
  becomes, condition)))` with the placeholders renamed to slots: the rule binds
  them like a lambda, so rules equal up to renaming are one node. Placeholders
  are numbered by first occurrence; inside commutative calls, interchangeable
  arguments (`a * b`) are tried in every order (up to 720 candidates) and the
  least rule in canonical order wins.
- **Matching** is syntactic, commutative, and associative-commutative (for
  functions registered as such, `add` and `multiply`): a placeholder directly
  under `add` may take several terms (`a + b` matches `x + y + z` in six ways).
  The search is complete and deterministic; arguments that do not commute
  (`Commutativity::AmongScalars`) and defaults are checked by rebuilding.
- **Domains** are proved from facts: the standard sets exactly, other sets only
  for pieces declared in them. The default `Complexes` therefore does not match
  calls of functions without a facts rule.
- **`where=`** is decided by the `always` operation when one is registered,
  otherwise from facts (orders and equality via the sign of the difference,
  membership, connectives). `Unknown` never fires; another match is tried.
- **Rule sets** compile into a discrimination net keyed on heads and arities
  (commutative calls by one representative argument head) plus a 128-bit
  signature filter; the first rule in order that fires wins, exactly as linear
  trial (`docs/measurements/2026-12-17-rewriting-decision-tree.md`).
- **`replace_matching`** makes one outermost pass by default; each rewrite is
  one recorded step (inputs: the part and the rule; library rules cite their
  `Verin.Rules.*` theorem). Its claim is
  `implies(and(rule equations), equal(expression, result))`; the checker never
  raises `ClaimRefuted` for a false user rule.
- **Bound symbols:** a symbol in a rule is the free one. Where a call binds a
  symbol (`for_all`, `limit`, and the others in
  [expressions and types](expressions-and-types.md)), a rule neither matches
  nor renames it. A rewrite that would put a symbol where a call binds it
  raises `InvalidArgument`, as `substitute` does.
- **Placeholders and scopes:** what a placeholder matched where the pattern
  binds `x` is about that `x`. It can go where `becomes` binds the same
  symbol again; a rule that would let it out does not apply, so
  `for_all(n, a > 0)` → `a > 0` rewrites only where `a` does not depend on
  `n`. A placeholder that matched one thing about a bound and a free `x` does
  not match either. A `where` condition may talk about the bound symbol. A
  rule may bind a symbol it matched: `h(n)` → `for_all(n, f(n) > 0)`.
- **Public spelling (2026-12-18):** Python uses `Rule(pattern, becomes=…,
  where=…)` and `replace_matching(pattern, becomes=…, where=…)`, or a rule or
  ordered list of rules without `becomes`. The generated Rust option is
  `r#where` and the generated C option is `where` (their constructors use
  the regular `ctx.rule`/`verin_rule` naming convention). There is no
  lowercase Python constructor, `condition=` alias, or public pass-order,
  repetition or step-count keyword.
- **Proposed, pending approval:** the placeholder option `default=` (Rubi's
  `a_.`; also lets `x^n` with `n` defaulting to 1 match `x`); a public
  fixed-point or innermost rewrite mode and its step limit. The internal
  matcher still supports these controls for engine callers.
- **Ordered associative matching:** when the registered function is
  associative but not commutative, a placeholder can bind a contiguous group
  of arguments. Matches never reorder the arguments.
- **Kind constraints:** `matches=Matrix` accepts expressions known to have a
  matrix shape, not just literal calls of the matrix constructor. Rust and
  C use the `matrix` function value as the kind marker.
- **Not yet:** deferred operations on placeholders, `from_python`, and
  preserving the original placeholder names when printing an alpha-normalized rule.

## Structural operations (as built, 2026-12-17, `verin-rewriting`)

Not approved design; names and conventions proposed (see open questions). All
of them visit each distinct node once (expressions are shared DAGs), so their
cost follows the number of distinct nodes, never the size written out.

- **`free_symbols()`**: the symbols an expression depends on, once each, in
  canonical order. It includes the head of an undefined function's call (`q`
  in `q(t)`, and in `q′(t)`), guard conditions, lambda bodies, and rule
  contents.
  Symbols that a call binds (`for_all(x, …)`, `limit(e, x, to)`) are not free,
  and pending values are forced.
- **`operation_count(unique=False)`**: a sum of `n` terms or a product of
  `n` factors counts `n - 1`, and every other call (powers included) and
  every application of an undefined function counts 1 (a derivative head
  `derivative_of(q, i)` is a call too, so `q′(t)` counts 2 and `q″(t)` 3). Containers (`tuple`,
  `matrix`), `hold`, placeholders, and leaves count 0. A guarded value counts
  only its value, and a lambda counts its body. So `x - y` is 2 (`x + (-1)·y`)
  and `x/y` is 2 (`x·y⁻¹`): Verin counts its own canonical form, not printed
  operators as SymPy's `count_ops` does. By default every occurrence counts:
  a part used twice counts twice, exactly, as an `Integer` beyond 64 bits.
  `unique=True` counts each distinct node once.
- **`substitute(replacements)`**: replaces symbols, or calls of undefined
  functions (`q(t)`) and of their derivatives (`q′(t)`), by values, all at
  once (`{x: y, y: x}` swaps). A call is replaced whole: `q(t)` is not part
  of `q′(t)`, so `{q(t): x}` leaves `q′(t)` as it is (substitute
  `{q′(t): u(t), q(t): x}` together to replace both). The
  result is rebuilt through construction, so it simplifies, and it can raise
  `Undefined` (`1/x` at `x = 0`). Any other key raises `InvalidArgument`
  pointing to `substitute_exact`. Where a call binds a symbol, that symbol
  and calls that mention it are not replaced (a bound `x` makes `q(x)`
  another one than outside), and a value that would be captured raises
  `InvalidArgument`.
- **`substitute_exact(replacements)`**: replaces nodes literally (`hold(x)`,
  `x + y` as a whole node, never part of `x + y + z`). A key given twice raises
  `InvalidArgument`.
- **`lift_repeated()`** (common subexpression elimination) returns
  `[reduced, s1, v1, s2, v2, ...]`: fresh symbols, each with its value in the
  input's terms, in dependency order (each value uses only earlier symbols).
  - **What is lifted:** any call, application, or guarded value that occurs
    at least twice, plus parts of sums and products shared by several of them
    (`a + b` in `a + b + c` and `a + b + d`). Products are searched only among
    scalars, and groups are found the way SymPy's `opt_cse` finds them
    (smallest shared group first).
  - **What is never lifted:** the whole expression, containers (`tuple`,
    `matrix`; pass several expressions as a tuple), binders, placeholders,
    lambdas, and pending values.
  - **The contract is exact:** substituting the definitions back gives the
    input node itself. So a sum is not shared with its negation (Verin keeps
    `-(a - b)` and `b - a` apart; SymPy shares them).
  - A node whose rebuild over fresh symbols would do more than reorder its
    parts keeps its value inside. A fresh symbol is a defined value, so
    `-s + s` cancels where `-t + t`, with `t` possibly undefined, does not.
  - The checker `substitute_back` (certificate kind `lifted_definitions`)
    substitutes the definitions in a bounded tree without invoking construction.
    It compares arguments modulo permutation and grouping for sums and scalar
    products, not for ordered function arguments or matrix products.
  - **Fresh symbols** print `_0`, `_1`, ... and are numbered from one past
    the largest fresh symbol already in the input. They depend only on the
    expression, never on workspace names.

## Sequences and table functions (approved 2026-12-19)

- `SequencePatternVariable("tail", minimum=0)` (a type) matches a run of arguments;
  `minimum=` says whether it may match none (0) or needs one or more (1). It splices
  only in argument lists: `Rule(f(x, tail), becomes=g(tail))`. Explicit runs use
  stored argument order (canonical order for a commutative head). Multiple runs
  backtrack from the shortest available prefix; a repeated name binds the same
  run. C gets an explicit sequence-pattern handle.
- `Function.from_table({(1, 2): 3})`: fixed tuple arity, exact keys; a missing key
  stays unevaluated and can resolve after substitution produces a key. Pure, so
  saved, cached, and translatable.
- `Function.from_python` callbacks are deferred until ownership, failure behavior,
  and re-registration are specified. A callback never acts as a pure rule.


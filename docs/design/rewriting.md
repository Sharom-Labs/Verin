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
`becomes=`, `where=`, or `matches=`. Python code enters Cedar only through
named functions:

- `Function.from_table({...})`: a function defined by a table; pure.
- `Function.from_python(name, fn)`: must be named; results that depend on it
  are not written to the disk cache unless it is declared deterministic;
  saving records its name, and it is registered again after loading; never
  sent to Lean.

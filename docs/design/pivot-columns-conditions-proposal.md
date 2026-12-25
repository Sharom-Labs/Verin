# Proposal: pivot columns require a selected row-reduction case

A pivot list belongs to the row-reduced matrix at the same parameter values.
It is not a property of an arbitrary symbolic matrix independent of those
values. For example, `Matrix([[a, 1], [1, a]])` has pivots `[0, 1]`
when `a² ≠ 1` and `[0]` when `a² = 1`. Rank alone does not resolve the
ambiguity: `Matrix([[a, b], [2*a, 2*b]])` has rank one both when `a ≠ 0`
and when `a = 0, b ≠ 0`, but the pivots are respectively `[0]` and `[1]`.

**Recommendation:** use the existing `RowReduction` as the single
case-bearing answer. Each case contains its condition, reduced matrix,
and ordered zero-based list of pivot columns. A caller can enumerate
`matrix.row_reduce().cases` or select a case with `.when(condition)`;
`.generic` is an explicit choice, and its condition still applies. For
the second example, the three alternatives are:

| Condition | Pivot columns |
|---|---|
| `a ≠ 0` | `[0]` |
| `a = 0 ∧ b ≠ 0` | `[1]` |
| `a = 0 ∧ b = 0` | `[]` |

Keep `matrix.pivot_columns()` as a short projection with its current
integer-list type, but make it succeed only when a single list is proved
valid on the input domain. For a conditional or undecided result, return
an explicit error directing the caller to `matrix.row_reduce()`. An
unconditional result does not require proving all reduced entries are
constant: only the pivot indices must agree. Avoid forcing every branch
for rational and other exact numeric matrices; their existing one-pass
elimination already supplies both the matrix and its pivot list.

Proving that one list works can require visiting many feasible cases.
Stop as soon as a second distinct pivot list is found, and put a work
limit on the case search; reaching the limit without a proof is an
undecided projection, not permission to return the generic list.

`row_reduction.pivot_columns` also returns a bare list, even on a selected
case. Keep the case or read its condition alongside those indices when
passing them on; the list alone does not preserve the case's scope.

A bare list cannot carry a condition through every interface. Returning
a guarded tuple in some calls and a list in others would change the
contract and make it easy for callers to discard the condition again.
The `RowReduction` projection keeps the list type, avoids introducing a
second case container, and makes the choice to use a generic branch
visible. A future verified projection should check the conditions or
require a proof that all feasible branches use the same list; checking
only nonsingular samples does not establish that.

The public behavior is unchanged pending a decision on this proposal.

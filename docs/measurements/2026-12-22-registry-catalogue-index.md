# Static catalogue lookup and startup costs (2026-12-22)

The earlier combined growth was from 187 to 212 declared operations (+13.4%).
To separate that growth from the implementation change, both sides below use
**the same 212 declarations**, including the matrix decompositions and the
variable-arity special functions. The full registry also contains three
internal operations; those are not in the denominator.

The probes read retired instructions and the allocation counters used by the
Rust tests. Fresh registry construction is timed separately from 1,000 passes
resolving each declared name and reading it back from its identifier, after
building the registry. The seed probe constructs its declaration vector before
measurement and validates that vector 100 times. The stock tests are measured
individually, each in a fresh process, so cold counts need not match a gate
that groups tests in the same process. Figures for repeated probes are divided
by the number of passes before normalizing by the declaration count.

| Region | Instructions/pass, before → after | Instructions/declared operation, before → after | Allocations/pass, before → after |
| --- | ---: | ---: | ---: |
| Fresh registry construction | 1,037,651 → 1,021,896 | 4,894.58 → 4,820.26 | 290 → 290 |
| Warm name and identifier round trip | 107,691 → 90,479 | 507.98 → 426.79 | 0 → 0 |
| Seed validation, declarations already collected | 9,457,292 → 5,626,319 | 44,609.87 → 26,539.24 | 635 → 4 |
| Cold declared-operation resolution test | 1,719,687 → 1,676,204 | 8,111.73 → 7,906.62 | 303 → 303 |
| Cold cacheability test | 1,703,109 → 1,641,138 | 8,033.53 → 7,741.22 | 300 → 300 |
| Cold C description test | 555,451 → 522,229 | 2,620.05 → 2,463.34 | 222 → 217 |
| Cold seed test | 9,591,468 → 5,642,164 | 45,242.77 → 26,613.98 | 640 → 9 |

Warm resolution dropped 16%; construction dropped 1.5%. The static names now
share one hash index: lookup probes that index rather than walking catalogues,
and validation checks earlier rows by name as each row is inserted. Index and
row storage are inline in normal registries, with overflow for larger custom
registries. Both builds allocate 106,885 bytes in the isolated construction
probe. The cold tests that retain the process-wide registry include the larger
inline array in its existing allocation (+1,552 bytes), but make no additional
allocations. The distinction between a head and its arity is retained even when
an overloaded head has no fixed arity.

Seed validation does not build a registry. It now formats diagnostics only
when a declaration is invalid, checks short parameter and choice lists without
allocating a set for each, and uses one set for duplicate operation names.
C descriptions are flattened at compile time, so enumerating them no longer
initializes a heap-backed table on the first query.

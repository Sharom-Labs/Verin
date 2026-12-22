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
| Fresh registry construction | 1,037,651 → 1,044,064 | 4,894.58 → 4,924.83 | 290 → 290 |
| Warm name and identifier round trip | 107,691 → 90,327 | 507.98 → 426.07 | 0 → 0 |
| Seed validation, declarations already collected | 9,457,292 → 5,589,028 | 44,609.87 → 26,363.34 | 635 → 4 |
| Cold declared-operation resolution test | 1,719,687 → 1,690,931 | 8,111.73 → 7,976.09 | 303 → 303 |
| Cold cacheability test | 1,703,109 → 1,666,139 | 8,033.53 → 7,859.15 | 300 → 300 |
| Cold C description test | 555,451 → 500,429 | 2,620.05 → 2,360.51 | 222 → 217 |
| Cold seed test | 9,591,468 → 5,642,173 | 45,242.77 → 26,614.02 | 640 → 9 |

Warm resolution dropped 16%; fresh construction changed by less than 1%.
The static names now share one hash index: lookup probes that index rather
than walking catalogues, and validation checks earlier rows by name as each
row is inserted. The full registry keeps the index and row references in
process-wide static storage, so no index allocation is needed on startup and
frozen registries do not carry their own buffers. An empty registry or a
registry with one catalogue needs no index allocation either. Both builds
allocate 106,885 bytes in the isolated construction probe. In the cold tests
that retain the process-wide registry, allocated bytes fall by 64 bytes and
the allocation count does not change. A variable-arity head remains a head
regardless of whether it has a fixed arity.

Seed validation does not build a registry. It now formats diagnostics only
when a declaration is invalid, checks short parameter and choice lists without
allocating a set for each, and uses one set for duplicate operation names.
C descriptions are flattened at compile time, so enumerating them no longer
initializes a heap-backed table on the first query.

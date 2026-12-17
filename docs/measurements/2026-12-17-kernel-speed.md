# Kernel construction speed (2026-12-17)

Follow-up to `2026-12-17-call-paths.md`, which found construction 1.3–1.9x slower
than symrs from Python. Retired instructions per call (macOS, Apple Silicon),
paired A/B on the same machine and build settings (release, `-j 3`):

- **before**: `main` at `15dfc11` (with the construction rows of the call-path
  example added), built from a clean export;
- **after**: branch `kernel-speed` at `bb7d985` (same `main` merged in).

## Rust (`cargo run --release -p cedar --example call_paths`)

Median of 15 rounds of 20,000 calls (100-term rows: 200 calls), loop subtracted.
"Fresh" adds a new pair of symbols each call; the others re-build interned values.

| Call | before | after | after / before |
|---|---:|---:|---:|
| `ctx.add(x, y)`, fresh | 6,651 | 2,929 | 0.44 |
| `ctx.add(x, y)`, interned | 5,667 | 403 | 0.07 |
| `ctx.multiply(x, y)`, interned | 5,274 | 403 | 0.08 |
| `x/x` = `multiply(x, power(x, -1))`, guarded `x ≠ 0` | 20,926 | 5,723 | 0.27 |
| `2x + 3x` | 25,958 | 6,931 | 0.27 |
| `content_hash(x)` | 63 | 32 | 0.51 |
| 100-term sum, one `construct` call | 251,342 | 123,524 | 0.49 |
| 100-term sum, folded `add` (99 calls) | 8,497,662 | 1,879,890 | 0.22 |

## Python (`just/compare_call_paths.py`)

All three on the same interpreter (CPython 3.14.0, the symrs venv's), median over
five processes (`PYTHONHASHSEED` 1–5) of the script's median of 15 rounds of
20,000 calls, loop included. symrs: native API, build of 2026-12-12 (branch
`unported-packages-continued`), not current symrs main.

| Call | before | after | symrs | after / symrs |
|---|---:|---:|---:|---:|
| `pass` (loop floor) | 323 | 323 | 323 | 1.00 |
| `x == y` | 854 | 838 | 1,715 | 0.49 |
| `hash(x)` | 2,043 | 1,120 | 1,178 | 0.95 |
| `x + y` | 7,938 | 2,147 | 5,399 | 0.40 |
| `x * y` | 7,558 | 2,148 | 5,763 | 0.37 |
| `x / x` (Cedar keeps the guard `x ≠ 0`) | 23,557 | 7,504 | 11,909 | 0.63 |
| `2*x + 3*x` | 33,778 | 12,537 | 48,249 | 0.26 |
| `str(s)` | 5,454 | 5,037 | 26,238 | 0.19 |
| `str(big)` | 14,468 | 12,669 | 126,780 | 0.10 |
| `repr(big)` | 19,848 | 16,800 | 126,809 | 0.13 |
| 100-term sum, `s = s + t` folded | 8,767,163 | 2,014,225 | 13,375,229 | 0.15 |

Every row now beats symrs. `hash` has the smallest margin: what remains is the
pyo3 slot call itself (a `__hash__` returning a constant costs the same within
noise). Between builds of identical binding code, `hash` moved by up to ±50
instructions; rows within one build are stable to a few instructions.

## What each change bought

Measured on `ctx.add(x, y)` interned unless noted (cumulative, in order):

1. **One argument list, identity recognized by its node, calls looked up before
   their node is built** (5,614 → 4,435). Construction used to allocate three
   vectors before the rule, intern the integer `0` on every `add` to compare
   against it, and box the arguments into a node just to look it up.
2. **Fast "nothing combines" exits in the Add and Multiply rules** (→ 2,386).
   The rules allocated per term (vectors, rationals) before finding that no two
   terms share factors or bases; now an allocation-free key check decides first.
3. **Inlined record lookups, cold error paths** (→ 2,110).
4. **Inline argument lists (eight handles), shard read locks, no guard
   normalization without guards** (→ 1,760). A `malloc`/`free` pair costs about
   300 instructions on macOS, more than most of a construction.
5. **Settled calls** (→ 393): once constructing `f(args)` is known to return the
   node `f(args)` unchanged (the rule kept it and required nothing), later
   constructions of exactly those arguments return it after one hash and one
   lookup. Not inside an assumed-facts scope, and not while recording.
6. **Python: operators keep the GIL** (about 600 instructions per operator),
   and **`hash` reads a field** folded from the content hash when the
   `Expression` is made (2,038 → 1,130; `x + y` pays about 80 for it).
7. **x/x**: integer exponents add directly instead of constructing their Add;
   a small-integer handle cache in the store; guarded values looked up before
   their node is built; guards and rule scratch lists on the stack; no hash sets
   for short visits (Rust x/x 14,547 → 5,723).
8. **Add rule slow path without per-term allocations** (`2x + 3x` 9,207 → 6,878).
9. **Adding to a long sum** inserts the new terms into the flattened sum's
   already sorted arguments by binary search (folded 100-term sum
   2,832,982 → 1,879,890).

Suspects checked and ruled out: the intern table already used a pass-through
hasher on the content hash, and child hashes were already stored per node.
`Arc<Settings>` clones and `Run::check` were not significant.

## Not done

- Fresh construction (2,929) is dominated by storing the new node (facts rule,
  boxing the arguments, the write lock, the arena slot, memory accounting) and
  by sorting fresh symbols by name; nothing large stands out.
- Canonical comparison of two symbols (about 90 instructions: two symbol-table
  lookups and a name comparison) dominates sorting a long fresh sum.
- The Python operator overhead (about 1,400 instructions above the engine) is
  mostly pyo3's slot trampoline and allocating the result object.

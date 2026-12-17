# Registry build speed (2026-12-17)

Every process start and every `import cedar` builds the registry: each area
registers its functions, operations, checkers, certificate kinds, and
properties, then `RegistryBuilder::finish` freezes them. The full build had
grown to about 4.0 million instructions in the test runner (debug) and about
30% in two merges; 6 functions had cost about 0.3 million.

Retired instructions (macOS, Apple Silicon), same machine and build settings:

- **before**: `main` at `e0c03ab`;
- **after**: branch `registry-speed`.

Measured with `cargo run [--release] -p cedar --example registry_build`
(counting allocator installed, so allocations are counted; each phase row
includes about 5,500 instructions of measurement). Today's full registry: 66
functions, 65 operations, 32 checkers, 26 certificate kinds, 24 properties.

## Full build, per phase (release, median of 21 warm builds)

| Phase | before | after | allocations before | after |
|---|---:|---:|---:|---:|
| core-functions | 65,563 | 27,046 | 48 | 25 |
| elementary-functions | 108,026 | 50,503 | 83 | 49 |
| sets | 63,530 | 17,730 | 26 | 13 |
| conditions | 14,403 | 7,484 | 11 | 0 |
| algebra | 17,434 | 7,660 | 11 | 0 |
| linear-algebra | 39,154 | 15,829 | 30 | 4 |
| calculus | 8,234 | 6,949 | 2 | 1 |
| rewriting | 23,020 | 12,010 | 16 | 3 |
| simplification | 6,742 | 5,615 | 1 | 0 |
| printing | 7,086 | 5,640 | 1 | 0 |
| parsing | 6,762 | 10,272 | 1 | 3 |
| checking | 62,787 | 29,560 | 99 | 32 |
| declaration lists | 13,106 | 13,107 | 7 | 7 |
| cacheable marks | 28,490 | 10,363 | 34 | 0 |
| `finish` | 281,709 | 36,274 | 143 | 10 |
| **`cedar::build_registry`** | **671,073** | **180,948** | **513** | **147** |
| dropping a registry | 85,470 | 30,744 | | |

The first build in a process (code and data touched for the first time) went
from about 1.19 million to 0.59 million instructions (sum of phases).

## Test runner (debug)

| Test | before | after |
|---|---:|---:|
| `cedar::registry::the_registry_builds`, instructions | 3,727,205 | 1,189,829 |
| allocations | 513 | 147 |
| peak heap | 68.2 KiB | 44.4 KiB |

Over the 636 measured regular-tier tests (full run against `main`'s
baselines): total instructions -8.0%, 88 tests down more than 10% (every test
whose support builds a registry; a wrong Jacobian entry: 8.1 to 5.5 million),
none up beyond tolerance, no peak heap up.

## Marginal cost and lookups

| | before (release) | after (release) | after (debug) |
|---|---:|---:|---:|
| one more function | 2,566 | 520 | 3,962 |
| one more operation, registered | 2,106 | 307 | 2,069 |
| one more operation, in `finish` | 2,591 | 469 | 6,101 |
| `registry.function(name)` | 1,138 | 200 | 1,307 |
| `registry.operation(name)` | 242 | 144 | 1,005 |

Measured on 1,024 extra entries over the full registry. Every cost is now
constant per entry except `finish`'s sort of operation names (n log n, by
8-byte prefixes as plain integers).

## Process start and Python import

| | before | after |
|---|---:|---:|
| Rust process start to first expression (`x + 2`), release | 15.68 M, 2.36 ms | 15.07 M, ~2.4 ms |
| `import cedar`, dev build (`just test-python`) | 114.8 M, 13.2 ms | 112.4 M |
| `import cedar`, release | 110.2 M, 13.7 ms | 109.3 M, 13.0 ms |

The registry is now about 2% of a Rust process start and under 1% of a release
`import cedar`. Most of the import is Python's own: `-X importtime` puts
`dataclasses` (with `inspect` and `re`) at about half of it.

## Runtime: paired A/B against `main`

`just bench --compare e0c03ab` over every workload (5 processes per build,
alternating): 283 same, 69 faster by 2–3% (probably name lookups on their
paths, which no longer allocate), none slower; geometric mean B/A 0.990.

## What was slow

- **SipHash and owned keys everywhere.** The function index was a `HashMap`
  keyed by `(String, Decorations)`: every registration cloned the name, hashed
  name and decorations with SipHash, and rehashed the whole table at each
  growth; every runtime lookup (`registry.function("I")`) allocated a `String`
  and cloned the decorations to build the key.
- **`BTreeMap<String, _>` for operations, checkers, and cacheable marks**:
  an owned name and tree inserts per registration, and `finish` rebuilt a
  `BTreeSet` of the declared names, a `HashMap<String, _>` index (cloning each
  name again), and a `Vec` per operation's checkers.
- **Linear scans** for duplicate fact slots and certificate kinds (quadratic).

## What changed

- One open-addressing index (`registry/index.rs`): 8-byte slots holding the
  high half of a 64-bit hash and a position, at most half full; a lookup is a
  hash, a probe, and one comparison of the entry itself, so equal hashes are
  harmless. Deterministic hashes (Cedar's own names, never untrusted input).
- Names stored back to back in one string (`registry/names.rs`): registering
  a name allocates nothing of its own.
- Functions compute their content hash and call prefix at registration
  (`finish` used to) and move unchanged into the registry.
- Checkers kept in one flat list with per-operation ranges, grouped in linear
  time; checkers and cacheable marks that name an operation before it is
  implemented are resolved in `finish`, with the same order and errors.
- Operation identifiers still follow name order: `finish` sorts 128-bit keys
  (8-byte prefix above the number) and compares full names only within shared
  prefixes; the names stay in registration order behind a permutation.
- Tables reserve a small first capacity (32 names or operations, 64 index
  slots); that one allocation lands on whichever area uses a table first
  (parsing's row rose by it).

Unchanged: every check and its error order (pinned by new kernel tests that
also pass on `main`), the registry fingerprint (`a79a93cf…` before and after),
and the public API.

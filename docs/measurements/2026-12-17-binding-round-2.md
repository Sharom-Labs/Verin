# Python binding round 2: call paths (2026-12-17)

Retired instructions per Python call (`just/compare_call_paths.py cedar`, release
`maturin develop`, macOS Apple Silicon, median of 15 rounds of 20,000 calls, loop included,
floor ≈ 336). "main" is main at `1f386b9` (kernel speed merged) with its own binding;
"binding-2" adds the class tree, workspaces held by values, scopes, and Ctrl-C.

| Call | main | binding-2 | change |
|---|---:|---:|---:|
| `x == y` | 880 | 896 | +2% |
| `hash(x)` | 1,206 | 1,180–1,380 | noisy across processes; same path (stored hash, now filled on first use) |
| `x + y` | 2,162 | 2,370 | +9.6% |
| `x * y` | 2,163 | 2,370 | +9.6% |
| `x / x` | 7,520 | 7,755 | +3.1% |
| `2*x + 3*x` | 12,500 | 13,066 | +4.5% |
| `str(s)` | 5,018 | 5,132 | +2.3% |
| `repr(big)` | 16,765 | 16,899 | +0.8% |
| `x < y` (new) | – | 2,330 | |

Where the ~210 instructions on `x + y` go: classifying the result for its class (one
`ctx.view`, about 100 measured by replacing it with a constant), subclass checks on the
`Symbol` operands (about 15 each), the workspace `Arc` held by each object, and the scope,
interrupt, and panic bookkeeping. A cheaper classification needs a kernel accessor (for
example the head of a node without a full `NodeView`, or the kind returned by
construction); that is the kernel lane's call.

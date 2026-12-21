# Incremental rebuilds of the extracted arithmetic model

The generated Lean models now retain Rust source paths, including macro
invocation paths, but omit line and column spans from the provenance
comments. Charon and Aeneas still receive spans for diagnostics; the
normalization is at the final Lean output boundary. Additions and
changes to actual Lean declarations still make `--check` fail until the
model is regenerated. A blank-line insertion in the Rust arithmetic
source at `crates/arithmetic/src/integer/arithmetic.rs` produced
byte-identical Lean output through the real extractor.

## Split by dependency, not by declaration count

Keep the model imported by the existing arithmetic proofs as the core.
Put additional independent entry points in generated leaf modules.
A leaf may import the core, but the core and unrelated proofs must not
import the leaf. In particular, don't add every leaf to a prelude that
all proofs import. Check the leaf as a separate Lake target; when a
proof actually uses it, only that proof and its dependants should
import it. A change to any definition used by the core still requires
rebuilding the affected proofs.

We tested this with the actual `Integer::prefers_native_product`
addition in `c38d73e8`. Its Lean declaration was the only model change
from first parent `f35d6ee3`. We moved that declaration verbatim to
`Verin.Extracted.Arithmetic.NativeDispatch`, importing the original
`Verin.Extracted.Arithmetic.Model` in the leaf. The original model was
byte-identical to the parent. We built `Verin` and `Verin.Audit` first to
warm the base, then disabled
Lake artifact caching for the incremental builds. We also removed any
previous build trace and output for `NativeDispatch` before timing the
first build of the leaf.

| Warm build | Total rebuilt Verin modules | Rebuilt proof modules | Elapsed |
| --- | ---: | ---: | ---: |
| No source edit | 0 | 0 | 9.76 s |
| Before split: add declaration to `Model.lean` | 393 | 388 | 3788.02 s |
| After split: add declaration in `NativeDispatch.lean` | 1 | 0 | 8.08 s |

Both timed builds completed through the audit. All 409 existing
`Verin.Verified` `.olean` files and the core model were byte-identical
after the leaf build. These are wall times on a shared machine, not
isolated CPU times; module counts show which work was avoided. The
leaf is a tested split design, not a change to the production
extractor's output layout.

All five uncached extraction checks passed on the normalization branch:
arithmetic, polynomials, elementary functions, Gaussian checking, and
Lean translation. The theorem-generation check also passed.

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
byte-identical to the parent. We built `Verin` and `Verin.Audit` first,
then disabled Lake artifact caching for the warm incremental probes.

| Warm build targets | Newly compiled Verin modules | Elapsed |
| --- | ---: | ---: |
| `Verin`, `Verin.Audit`, no change | 0 | 11.33 s |
| `Verin`, `Verin.Audit`, and the new leaf | 1 (the leaf) | 15.18 s |

All 409 existing `Verin.Verified` `.olean` files were byte-identical
after the leaf build. This tests the direction of the dependency, not
just whether the cache already had the artifacts. In the monolithic
control, putting the same declaration into `Model.lean` rebuilt the
other extracted arithmetic consumers and unrelated proof modules,
including integer, limb, and schoolbook arithmetic proofs. We stopped
that control once recompilation was observed, so there is no full
monolithic rebuild time to compare.

The leaf is a tested split design, not a change to the production
extractor's output layout.

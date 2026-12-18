# Opt-in Rubi proof replay

This Lake project joins Cedar's `lean/` to the local OSR fork. The regular
Cedar Lake project and gate do not use OSR. The fork is not published by
this project; use the exact clean revision in [`osr-revision`](osr-revision).
It must already be built at Cedar's Lean pin and use the same Mathlib pin.

From the Cedar checkout, point both projects at the existing package cache.
The following commands are for the shared development machine. If a package
link already exists, check that it points to that cache instead of replacing it.

```sh
export CEDAR_OSR_LEAN="$HOME/ws/osr-lean-fork"
export CEDAR_LEAN_PROJECT="$PWD/lean-osr"
export LEAN_NUM_THREADS=1
export GIT_ALLOW_PROTOCOL=file MATHLIB_NO_CACHE_ON_UPDATE=1
shared="$HOME/ws/cedar/lean-rules/lean/.lake/packages"
test -d "$shared/mathlib/.lake/build" || exit 1
for project in lean lean-osr; do
  mkdir -p "$project/.lake"
  test -e "$project/.lake/packages" || ln -s "$shared" "$project/.lake/packages"
done
(cd lean-osr && nice -n 10 lake update --keep-toolchain && nice -n 10 lake build)
```

Do not let Lake clone Mathlib. A missing shared dependency or an incompatible
pin is a setup error, not a reason to download another copy. `lake update`
records the OSR path in the local manifest; rerun it if you move the fork.

Declare the integration variable and parameters real, and record the
`integrate(..., method="rubi")` call. Then certify its result with `minimum_evidence="lean_certified"` in this project. `to_lean` emits
its whole-claim proof. If only a narrower real branch checks, the programmatic
batch replay (`lean_certify`) reports the exact proved theorem in `reasons`
and preserves the original evidence level. Complex answers, held integrals,
unproved rule instances, and unsupported translations do not get upgraded
by a citation. Piecewise primitives with parameter-only tests are checked
in first-match order, with a proof for each branch. Tests that depend on the
integration coordinate need a boundary proof and are not treated as simple
parameter splits. Cedar's existing guarded fractional-power lemmas are
replayed separately from the OSR integer-power theorems.

To run the opt-in tests and the survey (the TSV has the same format as in
[`osr-proof-queue.md`](../docs/design/osr-proof-queue.md#reproduction)):

```sh
cargo test -p cedar-checking --test checking rubi_ -- --ignored
CEDAR_RUBI_PROBLEMS=/absolute/path/to/sample.tsv CEDAR_RUBI_SECONDS=2 \
  cargo test --release -p cedar-checking --test checking lean_coverage_on_rubi_problems \
    -- --ignored --nocapture
```

Set `CEDAR_RUBI_AUDIT=1` to include recorded citations and answer shapes in
the survey log without changing which goals count as accepted.

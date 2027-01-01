# Opt-in Rubi proof replay

This Lake project joins Verin's `lean/` to the local OSR fork. The regular
Verin Lake project and gate do not use OSR. The fork is not published by
this project; use the exact clean revision in [`osr-revision`](osr-revision).
It must already be built at Verin's Lean pin and use the same Mathlib pin.

From the Verin checkout, set `VERIN_OSR_LEAN` to the prepared OSR checkout
and `VERIN_LEAN_PACKAGES` to a directory containing the already-built Lake
packages. If a package link already exists, verify that it points to that
cache instead of replacing it.

```sh
: "${VERIN_OSR_LEAN:?Set VERIN_OSR_LEAN to the OSR checkout}"
export VERIN_OSR_LEAN
export VERIN_LEAN_PROJECT="$PWD/lean-osr"
export LEAN_NUM_THREADS=1
export GIT_ALLOW_PROTOCOL=file MATHLIB_NO_CACHE_ON_UPDATE=1
shared="${VERIN_LEAN_PACKAGES:?Set VERIN_LEAN_PACKAGES to the Lake package directory}"
test -d "$shared/mathlib/.lake/build" || exit 1
for project in lean lean-osr; do
  mkdir -p "$project/.lake"
  test -e "$project/.lake/packages" || ln -s "$shared" "$project/.lake/packages"
done
(cd lean-osr && nice -n 10 lake update --keep-toolchain && nice -n 10 lake build @verin_osr_replay @verin)
```

Name both targets: claims may import any module of Verin's library, and the
replay target alone builds only a few of them. A project in which either one
is out of date is refused.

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
parameter splits. A step with a non-integer exponent replays the rule's
proof under OSR's extension `fractional_powers/1` (`CRule.HoldsF`) the same
way as a v1 proof.

To run the opt-in tests and the survey (the TSV has the same format as in
[`osr-proof-queue.md`](../docs/design/osr-proof-queue.md#reproduction)):

```sh
cargo test -p verin-checking --test checking rubi_ -- --ignored
VERIN_RUBI_PROBLEMS=/absolute/path/to/sample.tsv VERIN_RUBI_SECONDS=2 \
  cargo test --release -p verin-checking --test checking lean_coverage_on_rubi_problems \
    -- --ignored --nocapture
```

Set `VERIN_RUBI_AUDIT=1` to include recorded citations and answer shapes in
the survey log without changing which goals count as accepted.

# Local Angreal v0 oracle (proposed names)

Build the `verin-oracle` binary from the `verin-oracle` crate:

```sh
cargo build --release -p verin-oracle
```

Put `target/release` first on PATH for Angreal (including the editor).
Verin is its default local oracle. The binary needs no network, Lean
installation or runtime data files. The normative versioned protocol is
Angreal's `docs/design/protocol.md`, not a second schema here.

## Gate integration

Prepare a clean Angreal checkout at `bdcc2205f36cddec1b4bd14818729c8eb67226e8`
with its pinned Lean toolchain and Lake dependencies built (`just build` in
Angreal). Set `ANGREAL_DIR` to its absolute path. The default for linked worktrees is `<worktree>/../../angreal/main`. The gate does not fetch or switch
that checkout. Update the pin in `just/angreal.py` with this page when
adopting a new client revision.

Every gate builds `verin-oracle`, puts this build's debug binary directory
first on PATH, and runs Angreal's `just test-verin` under a shared lock.
`Tests/Verin.lean` disables the oracle cache and exercises discovery, the
handshake, search, decoding and Lean replay of equality, divisibility and
Bézout certificates, including rejected and missing witnesses. No Sage is
needed. This client test is independent of the Verin `--lean-build` tier.

## Certificates and trust

The only capability is `ideal_membership` over ℚ. The oracle obtains a
[Gröbner basis with cofactors](groebner-bases.md) from Verin's public
polynomial API and divides the goal by the basis. For zero remainder, it
composes the quotients with the basis cofactors and sends one sparse cofactor
per **original** hypothesis. This is the witness Angreal checks in Lean;
a successful oracle response is not itself a proof. A nonzero remainder
returns `not_found`, not a certificate of non-membership. The advertised
backend version must change when the answers or certificate encoding change.

## Bounds and failure handling

Input and output frames are limited to 1 MiB including LF. The oracle
accepts up to 128 variables and 64 hypotheses; coefficient strings in
both directions are at most 4,096 bytes. Monomial total degrees must fit
in `u32`. In addition, the goal's total degree cannot exceed 1,048,576:
expanding even a sparse goal such as `x^N - 1` by `x - 1` can generate a
term for each degree. This guard applies regardless of platform.

Each request has an 8-second cooperative deadline, leaving time to deliver
a response before the client's default 10-second timeout. Override it with
`--timeout-ms MILLISECONDS`. The default resident-memory allowance is
512 MiB (`--memory-mib POSITIVE_MIB`). RSS is sampled at engine checkpoints
on Linux and by an independent monitor on macOS; it is not an allocation
quota. Limit failures return `resource_limit`, not a membership conclusion.
A response that cannot fit even with the certificate omitted is sent as
an uncorrelated diagnostic and ends the session.

There is no cancellation message in v0. A stdin reader observes client EOF
even while the solver is busy and cancels the run; the process exits rather
than reusing a session with an outstanding response. Clients should still
terminate and discard a timed-out child. Malformed payloads receive
`invalid_input`; framing or envelope failures end the session after the
error response. Unknown protocol versions get an uncorrelated diagnostic
with empty `id` and `kind` (no `kind` on `hello_result`).

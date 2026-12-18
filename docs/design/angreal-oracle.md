# Local Angreal v0 oracle (proposed names)

Build the `verin-oracle` binary from the `verin-oracle` crate:

```sh
cargo build --release -p verin-oracle
```

Point the Angreal client at `target/release/verin-oracle` (with `.exe` on
Windows). The binary needs no network, Lean installation, or runtime data
files. It speaks Angreal v0 newline-delimited JSON on standard input and
output and stays alive for multiple sequential requests after `hello`.

A session looks like this, with the client sending the first and third lines:

```json
{"protocol":"angreal/0","type":"hello","id":"hello"}
{"protocol":"angreal/0","type":"hello_result","id":"hello","oracle":{"name":"verin","version":"2+verin-0.0.0","capabilities":["ideal_membership"]}}
{"protocol":"angreal/0","type":"request","id":"example","kind":"ideal_membership","input":{"variables":1,"hypotheses":[[["1",[[0,1]]]]],"goal":[["1",[[0,2]]]]}}
{"protocol":"angreal/0","type":"response","id":"example","kind":"ideal_membership","status":"ok","certificate":{"cofactors":[[["1",[[0,1]]]]]}}
```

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

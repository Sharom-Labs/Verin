# Local Angreal v0 oracle (proposed names)

Build the `verin-oracle` binary from the `cedar-oracle` crate:

```sh
cargo build --release -p cedar-oracle
```

Point the Angreal client at `target/release/verin-oracle` (with `.exe` on
Windows). The binary needs no network, Lean installation, or runtime data
files. It speaks Angreal v0 newline-delimited JSON on standard input and
output and stays alive for multiple sequential requests after `hello`.

A session looks like this, with the client sending the first and third lines:

```json
{"protocol":"angreal/0","type":"hello","id":"hello"}
{"protocol":"angreal/0","type":"hello_result","id":"hello","oracle":{"name":"verin","version":"1+cedar-0.0.0","capabilities":["ideal_membership"]}}
{"protocol":"angreal/0","type":"request","id":"example","kind":"ideal_membership","input":{"variables":1,"hypotheses":[[["1",[[0,1]]]]],"goal":[["1",[[0,2]]]]}}
{"protocol":"angreal/0","type":"response","id":"example","kind":"ideal_membership","status":"ok","certificate":{"cofactors":[[["1",[[0,1]]]]]}}
```

## Certificates and trust

The only capability is `ideal_membership` over ℚ. The oracle obtains a
[Gröbner basis with cofactors](groebner-bases.md) from Cedar's public
polynomial API and divides the goal by the basis. For zero remainder, it
composes the quotients with the basis cofactors and sends one sparse cofactor
per **original** hypothesis. This is the witness Angreal checks in Lean;
a successful oracle response is not itself a proof. A nonzero remainder
returns `not_found`, not a certificate of non-membership. The advertised
backend version must change when the answers or certificate encoding change.

## Bounds and failure handling

The input frame limit is 1 MiB including LF. The oracle accepts up to 128
variables, up to 64 hypotheses, and input coefficient strings up to 4,096
bytes. Gröbner computation requires monomial total degrees to fit in `u32`.
A request has a cooperative 10-second engine deadline (override with
`--timeout-ms MILLISECONDS`) and a sampled 512 MiB resident-memory limit where
Cedar has process-memory measurements. The engine deadline is not a client
transport deadline. An interrupted computation returns `resource_limit`;
that error does not claim anything about membership.

On timeout or cancellation at the client, terminate and discard the child
and start a fresh session later. There is no cancellation message in v0.
Close stdin to end an idle session. Requests with invalid payloads receive
`invalid_input`; framing or envelope failures end the session after the
error response. When the envelope cannot be parsed, missing `id` and `kind`
are represented by empty strings in the diagnostic; it is not a correlated
response to any outstanding request.

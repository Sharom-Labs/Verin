# Principles

## Priorities (approved 2026-12-16)

1. **Correctness** outranks everything. A computer algebra system with bugs is
   not worth much.
2. **Certification** is Verin's identity: every result should be certifiable,
   and certified on request. Design never takes a shortcut that makes a result
   uncertifiable.
3. **Speed** must be competitive with Mathematica and Sage: parity on heavy
   kernels, ahead through the persistent cache, resumable computations,
   parallelism, and low per-call overhead. Speed never costs certifiability.

Tie-breaks: if a speedup would make results uncertifiable, certification wins.
If certification would slow every plain call, speed wins and certification
moves behind an opt-in.

## Follow Lean and Mathlib (approved 2026-12-16)

- Verin follows Lean and Mathlib's mathematical structure: types and domains,
  rings and fields, extended reals for infinities, matrices over a ring.
- **No junk values, ever.** Lean defines `x/0 = 0` for convenience; Verin never
  does. Undefined values raise or carry a guard, and certificates prove
  definedness.
- **Where it is a real convention, follow Lean unless there is a good reason not
  to** (approved 2026-12-17). Example: `0**0 = 1`, the empty product, as in
  Mathlib, so `x**0 = 1` needs no guard. A junk totalization (such as `x/0 = 0`
  or `0**a = 0` for `Re(a) ≤ 0`) is always a good reason not to.
- A symbol is a value in its domain (in Lean: a variable plus a membership
  hypothesis), never a separate numeric type.
- Names stay full words; the mapping to Lean names lives in the translation
  layer.
- Where Lean's structure proves limiting for practical reasons, deviate case by
  case and record why.

## Naming

- **Full words**, no shorthand (`linear_algebra`, `polynomials`,
  `FiniteField`). `ctx` / `Ctx` is the one accepted exception. Abbreviations
  such as `lu` and `qr` only where unambiguous.
- **Minimum surprise:** the same concept has the same name and parameter
  everywhere.
- **"Domain"** always means the set something belongs to.
- **Exact strings:** a misspelled string never works; errors suggest the
  closest valid choices.
- **Mapping arguments run "from: to"**, as in `substitute({x: 2})`.
- A parameter that takes a collection of variables also accepts a single one
  directly; a string is never treated as a collection of characters (approved
  2026-12-16).

## Methods and free functions (approved 2026-12-16)

Operations are methods on the value, and everything chains. A free function is
allowed only for one of these reasons:

1. **Mathematical notation:** `Function` values such as `sin`, `gamma_function`,
   and `binomial`; calling one builds a `FunctionCall`.
2. **Symmetric in several arguments:** `maximum`, `minimum`, `gcd`, `lcm`,
   `multinomial`.
3. **No Verin value to call a method on:** strings and plain Python numbers, as
   in `exact("0.1")`, `recognize(3.14159)`, and number theory on integers.
   These also accept Verin values.
4. **Workspace and environment:** `settings`, `save`, `load`, `use_cache`,
   `cache_status`, `characters`.
5. **Builders for several objects at once:** `pattern_variables`, `as_set`.
6. **Dialect interop.**

No function duplicates a method (`abs` beside `.magnitude` is the existing
exception). Specific twins may be added later, case by case.

## Designed for Aeneas and Anneal (approved 2026-12-16)

Code is written so that it can be verified later with Aeneas (safe Rust
translated to Lean) and Anneal (unsafe Rust, specified in Lean). See
[architecture](architecture.md#verification-friendly-code).

## Project rules (approved 2026-12-17)

- **License:** MIT OR Apache-2.0 OR BSD-3-Clause, the same three as symrs.
  Contributions under the same three, with a Developer Certificate of Origin
  sign-off.
- **Every answer is checkable, by rule:** each operation's declaration names
  its certificate kind and checker; "none" needs a written reason. Checker
  coverage and refuted claims (which must stay at zero) are tracked from the
  first operation.
- **Every format is versioned from the first byte:** save files, the disk
  cache, certificates, and the C API. No stability is promised yet, but the
  version field exists.
- **Real workloads are benchmarked from the first landing,** in instruction
  counts, against stored Mathematica, Sage, and symrs numbers. Speed
  regressions are caught like test failures.
- **Design pages record why, not only what:** each decision keeps the
  alternatives rejected and the reasons, before other developers join.

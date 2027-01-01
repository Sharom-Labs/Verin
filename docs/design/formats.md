# Formats

**Proposed** (2026-12-17, with the first format: certificates). Every format
is versioned from the first byte ([principles](principles.md#project-rules-approved-2026-12-17)).
This page sets the pattern every later format (save files, the disk cache,
the C API's serialized values) follows.

## Rules

1. **One header for every binary format,** 16 bytes:
   - bytes 0–7: the Verin magic `89 56 45 52 49 4E 0D 0A` (`\x89VERIN\r\n`);
   - bytes 8–11: a four-letter ASCII tag naming the format (`CERT`, `STEP`);
   - bytes 12–15: the format version, a little-endian `u32`, starting at 1.

   The high first byte and the CR LF catch text-mode transfers and
   truncation, as in PNG. A reader rejects another magic, tag, or version
   with an error naming what it found and what it reads; it never guesses.
2. **Any change to a layout bumps its version.** No stability is promised
   yet: a build reads only the version it writes. Readers for older
   versions are added when stability is promised, not before.
3. **Deterministic:** the same value always encodes to the same bytes, on
   every machine and in every workspace. Nothing depends on interning order,
   identifiers, addresses, or hash-map order. Variable-length integers are
   always in their shortest form, and readers reject any other form, so
   equal values have equal bytes and a hash of the bytes identifies the value.
4. **Names, never identifiers:** functions, operations, certificate kinds,
   and theorems are written by exact name (plus decorations); workspace and
   registry identifiers never leave the process.
5. **Payloads version separately.** A certificate kind's payload layout has
   its own version (`CertificateKindDescriptor.format_version`), written
   next to the kind's name, so a kind can change without a new container.
6. **Readers distrust their input:** lengths are checked against the bytes
   left before anything is allocated, every reference must point backward,
   and trailing bytes are an error.
7. **No serialization framework.** The encodings are a few hundred lines of
   plain code over a byte buffer: no dependency, nothing generated, and
   simple enough to verify (the checking crate is an Aeneas target).
8. **Each layout is documented** in the module that writes it, field by
   field, and has round-trip tests that also check rewriting gives the same
   bytes and that a second workspace gives the same bytes.

## Primitives

- Unsigned integers: LEB128 (seven bits per byte, low bits first).
- Strings: byte length, then UTF-8.
- Integers of any size: a sign byte (0 nonnegative, 1 negative), the limb
  count, then 64-bit little-endian limbs, least significant first, with no
  leading zero limb (zero has none and is never negative).
- Optional values: a byte 0, or 1 followed by the value.

## The expression table

Formats that carry expressions start their body with one table: every node
the value refers to, once each, children before parents, numbered from 0 in
first-reference order. Values then refer to nodes by number, so shared
subexpressions are written once. Reading rebuilds each node through `ctx`
(calls are constructed again; canonical nodes reconstruct to themselves).
Pending values and fresh symbols cannot be written in version 1. Node
layouts: `crates/format/src/expressions.rs`.

## Formats so far

| Tag | Version | Contents | Layout |
|---|---|---|---|
| `CERT` | 1 | one certificate: kind and payload version, claim, payload, cited theorems | `crates/format/src/certificate.rs` |
| `STEP` | 1 | recorded steps: operation calls and constructions, with values, conditions, assumed facts, and cited theorems | `crates/format/src/steps.rs` |
| `CACH` | 5 | one disk cache entry: checksum, key, build identity, the call as bytes of its own (the operation's name, the settings that affect the result, and the arguments), then the result, and optionally the steps | `crates/storage/src/entry.rs` |
| `WORK` | 3 | a save file: engine version, save date, published symbol registry, named items (values, lists, tuples, mappings), and optional `CACH` entries | `crates/storage/src/save/format.rs` |
| `VALU` | 1 | one value, for the C API's `verin_value_serialize` (proposed) | `crates/c/src/exports/serialization.rs` |

Formats in other crates build on the same header and value encoding through
`verin_format::{header, body, ValueWriter, ValueReader}`: one
expression table first, then fields in the format's own order, with values
and steps encoded exactly as in `STEP`.

`CACH` adds a checksum (16 bytes, of everything after it) because a damaged
cache entry must be detected and treated as a miss; the other formats are
checked by their strict readers. A `WORK` file is deterministic except for
its save date, given the same registry, ordered items, and carried cache
entries. Versions 1 and 2 remain readable but only restore symbols reached
by their expression table.

The `rewrite_chain` payload (version 2) is one tuple per step, after an
optional identity header. Statement and payload calls with guarded operands
use a literal-call node tag so reading never runs their constructors.
An older rewrite-chain statement with guards around the equation is
rejected: the format cannot recover which operand each outer guard belonged
to. Regenerate its certificate from the operation.
See `crates/checking/src/certificate/mod.rs`.

## Alternatives rejected

- **serde with bincode, CBOR, or MessagePack:** a dependency in a crate meant
  for verification, encodings that are not canonical by default (map order,
  integer widths), and identifiers that would leak through derived
  implementations. Our values are few and simple.
- **A text format (JSON, S-expressions):** larger and slower, and canonical
  only with extra rules. Text forms of certificates for people already exist:
  printing, and `to_lean`.
- **Version per field or tagged extensible records (protobuf style):**
  useful once stability is promised; premature while every change may bump
  the version.

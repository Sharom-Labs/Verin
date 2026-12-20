# Optional GMP arithmetic

Verin defaults to its portable Rust integer arithmetic. For a native
64-bit, little-endian macOS or Linux build, install the shared GMP
library and its development headers, a C compiler and `pkg-config`.
Enable the arithmetic crate's `gmp` feature when building the engine:

```sh
cargo build --release -p verin -p verin-arithmetic --features verin-arithmetic/gmp
cargo build --release -p verin-c-library -p verin-arithmetic --features verin-arithmetic/gmp
```

The second command uses the same backend through the existing C ABI; no
header or call changes. Omit the feature to build with no GMP dependency.
On other targets, including WebAssembly and cross builds, the feature
leaves the Rust implementation in use. No build downloads or bundles GMP.
Use `PKG_CONFIG_PATH` if the installation is not on the usual search path.

The build links only the shared GMP library, never the static archive.
GMP is available under the LGPL; the installed shared library can be
updated or replaced independently subject to its ABI and license.
The build checks that GMP uses 64-bit limbs with no nail bits. Rust passes
borrowed input limbs and supplies both output buffers; Rust still owns
normalization, sign handling and floor rounding. Nothing in the public
value representation depends on GMP. The default, extracted arithmetic
model is the portable one.

Only large products and quotient/remainder division can use GMP. Small
operations, calls outside the checked operand-size range and calls with
an engine, memory, or time limit stay on Rust. Cancellation is checked
before and after a bounded GMP call; the library does not offer a
checkpoint within it. This does not change the separate GCD algorithm.
The [paired measurements](../measurements/2026-12-20-gmp-numerics.md)
compare the default and GMP builds on the same numeric workloads.

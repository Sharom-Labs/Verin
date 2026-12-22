# Optional GMP arithmetic

The published Linux and macOS Python wheels use GMP by default (approved
2026-12-21); everything else defaults to Verin's portable Rust integer
arithmetic, which stays reasonably competitive and gives identical results.
For a native
64-bit, little-endian macOS or Linux build, install the shared GMP
library and its development headers, a C compiler and `pkg-config`.
Enable the Cargo feature when building the Rust engine or the C library:

```sh
cargo build --release -p verin --features gmp
cargo build --release -p verin-c-library -p verin-arithmetic --features verin-arithmetic/gmp
```

The second command uses the same backend through the existing C ABI; no
header or call changes. Omit the feature to build with no GMP dependency.
On other targets, including WebAssembly and cross builds, the feature
leaves the Rust implementation in use. Use `PKG_CONFIG_PATH` if the
installation is not on the usual search path.

## Python builds

For an opt-in, host-local Python wheel, run this from the repository root:

```sh
maturin build --release --manifest-path crates/python/Cargo.toml --features gmp --auditwheel skip
```

Install the resulting wheel into the intended environment with
`uv pip install PATH_TO_WHEEL`. The GMP wheel uses the same name and
version as the portable wheel; use separate output directories if building both.
The feature is off in the ordinary Python build and requires no change to
Python code. The opt-in wheel is not self-contained: the installation or
runtime environment must provide the ABI-compatible shared GMP library
where the loader can find it. Do not use this option for standard wheels.
`--auditwheel skip` avoids bundling the library through wheel repair.

## Licensing and redistribution

GMP is dual-licensed under LGPLv3-or-later or GPLv2-or-later, at the
recipient's option. Verin dynamically links a system copy of GMP only in
opt-in local builds. The Verin project does not distribute GMP: the build
neither downloads nor bundles it, and standard Verin wheels do not link it.

If you distribute a GMP-enabled build under the LGPLv3 terms, include a
prominent notice that it uses GMP under the LGPL and provide copies of the
GPLv3 and LGPLv3 texts. Keep the library replaceable with an ABI-compatible
modified copy, and do not restrict modification of the library portions or
reverse engineering to debug those modifications. Provide installation
information where the license requires it. If you also ship GMP, retain its
copyright and license notices and make the corresponding source for the
shipped library, including any changes, available as required by the
license. If you choose the GPL instead, follow its terms for the distribution.

## Arithmetic and limits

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

## Backend parity in the gate

`just test-integer-backends` checks the same exact large integer and rational
products, floor quotients, and remainders with and without the Cargo feature.
It also checks against a run that forces the portable kernels and confirms
that the requested backend is active. This step builds just the arithmetic
test binary; the workspace, C, and Python suites still run once on Rust.
Supported native macOS/Linux gate hosts need shared GMP, headers, and
`pkg-config`; other hosts run the portable side only.

The [paired measurements](../measurements/2026-12-20-gmp-numerics.md)
compare the default and GMP builds on the same numeric workloads.

For the two remaining wide complex gaps after the pure-Rust improvements,
see the [paired power and logarithm comparison](../measurements/2026-12-20-gmp-complex-power-log.md).

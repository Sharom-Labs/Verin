# Optional GMP arithmetic

Verin defaults to its portable Rust integer arithmetic. For a native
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

## Python builds and redistribution

For an opt-in, host-local Python wheel, run this from the repository root:

```sh
maturin build --release --manifest-path crates/python/Cargo.toml --features gmp --auditwheel skip
```

Install the resulting wheel into the intended environment with
`python -m pip install PATH_TO_WHEEL`. The GMP wheel uses the same name and
version as the portable wheel; use separate output directories if building both.
The feature is off in the ordinary Python build and requires no change to
Python code. The opt-in wheel is not self-contained: the installation or
runtime environment must provide the ABI-compatible shared GMP library
where the loader can find it. Do not use this option for standard wheels.
`--auditwheel skip` avoids bundling the library through wheel repair.

GMP is available under the LGPL. These builds neither download GMP nor
statically link it. They leave the library separately replaceable subject
to its ABI and license. If redistributing a build with GMP, account for
GMP's license notices, source obligations, and the recipient's ability to
replace the shared library; the opt-in build is not a distribution policy.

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
The [paired measurements](../measurements/2026-12-20-gmp-numerics.md)
compare the default and GMP builds on the same numeric workloads.

For the two remaining wide complex gaps after the pure-Rust improvements,
see the [paired power and logarithm comparison](../measurements/2026-12-20-gmp-complex-power-log.md).

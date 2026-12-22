# GMP arithmetic and redistribution

Published Linux and macOS Python wheels use GMP by default (approved
2026-12-21). They dynamically link a bundled copy of GMP. Rust crates, C
libraries built from source, source installs of the Python package, and
WebAssembly default to portable Rust arithmetic. Windows wheels are portable
until there is a supported GMP build.

## Optional native builds

On native 64-bit little-endian Linux or macOS, install the shared GMP library
and its headers, a C compiler and `pkg-config`, then enable the Cargo feature:

```sh
cargo build --release -p verin --features gmp
cargo build --release -p verin-c-library -p verin-arithmetic --features verin-arithmetic/gmp
```

The C ABI and headers are unchanged. Omitting the feature needs no GMP
installation. On unsupported targets (including WebAssembly and cross builds),
the feature leaves the Rust implementation in use. Use `PKG_CONFIG_PATH` for
GMP installations outside the usual search path.

For a local, system-linked Python wheel instead of a distributable wheel:

```sh
maturin build --release --manifest-path crates/python/Cargo.toml --features gmp --auditwheel skip
```

That wheel requires a compatible shared GMP library on the runtime loader's
search path. Do not upload it as a release asset. Ordinary Maturin builds and
the sdist do not set `gmp`; the published-wheel recipe enables it explicitly.

## Building published wheels

Run **Build published Python wheels** on the release tag. It builds native
x86-64 and ARM64 wheels in manylinux 2.28 containers and on macOS runners
(macOS 11 minimum), using the CPython 3.11 stable ABI. Attach the checked wheel
artifacts to the release, alongside the source archive and any portable Windows
wheels. **Publish to PyPI** checks the release assets again before uploading.

To run the same recipe locally, use a native macOS host or a manylinux 2.28
build environment with Rust, Python 3.11, `pkg-config`, a C toolchain, `make`,
Maturin, `wheel`, and either `patchelf` (Linux) or `delocate` (macOS). Use the
Python from the environment where those build tools are installed:

```sh
python just/python_wheels.py build --out dist
python just/python_wheels.py check dist/*.whl
```

The builder checks the SHA-256 of the original GMP 6.3.0 source archive (pass
`--source` to use an offline copy). It configures GMP with `--enable-shared
--disable-static --disable-cxx`, enabling runtime CPU selection on x86-64 with
`--enable-fat`. Both the GMP and Rust builds are limited to two jobs (pass
`--jobs 1` to reduce that further). There are no source patches. On Linux, Maturin repairs the
wheel with `patchelf`; on macOS, `delocate-wheel` repairs it. This copies GMP
into the wheel and rewrites the extension's dependency to resolve there.
After the build prefix is removed, the builder installs the repaired wheel
in a fresh virtual environment with no loader overrides, verifies the path of
the **loaded** GMP library, and checks exact large multiply and divide results.

## Licensing and replacing the bundled library

Recipients may choose LGPLv3-or-later or GPLv2-or-later for the GMP part.
Each published GMP wheel includes the original, complete corresponding
GMP source archive in `.dist-info/gmp-source/` and the GMP notice and GNU
license texts in `.dist-info/licenses/gmp/`. The archive includes upstream
copyright notices; the wheel's metadata lists the separate license terms.
A copy of the wheel contains the corresponding source without relying on a
source offer or a future download. Verin's own license terms are unchanged.

To use a modified build of GMP, build the shared library from the bundled
source with the same OS, architecture and ABI (64-bit limbs, zero nail bits).
Locate the installed `libgmp*.so*` or `libgmp*.dylib` with `pip show -f verin`.
Replace that file, preserving its installed filename, while Verin is not
running. On macOS, apply `codesign --force --sign - FILE` if the loader requires
it. The distribution does not prohibit modifying GMP or reverse engineering
for debugging such modifications. If redistributing, preserve the notices,
license texts, and corresponding source for the version actually shipped.

## Arithmetic, limits, and the gate

The build checks the shared library's limb and size ABI. Rust owns
normalization, sign handling, and floor rounding, and supplies GMP's output
buffers. Only sufficiently large products and quotient/remainder division can
use GMP; the GCD algorithm is unchanged. Operations with an engine, memory, or
time limit use portable kernels with checkpoints. GMP calls have checkpoints
before and after the bounded native call, not within it.

`just test-integer-backends` is part of the merge gate. It runs the same seeded
wide integer and rational cases with and without the Cargo feature. The tests
check signed products and floor remainders against a portable call as well as
exact arithmetic identities, and reject a GMP test run that silently selected
Rust. The step builds only the leaf arithmetic test crate twice; the full Rust,
C, and Python gate suites run once, on the portable backend as before. The
native-backend gate therefore needs shared GMP and development headers on
supported macOS/Linux hosts; unsupported hosts run only the portable cases.

See the [paired numeric measurements](../measurements/2026-12-20-gmp-numerics.md)
and [complex power/log comparison](../measurements/2026-12-20-gmp-complex-power-log.md).

# Scaling exact matrix inverses (2026-12-21)

The fixtures are `inverse_rational` and `inverse_polynomial` in the
Mathematica sweep harness: seeded dense rational matrices and seeded dense
matrices with affine entries in one indeterminate. The rational result is
a matrix of reduced fractions; the polynomial result is a guarded matrix
of reduced rational functions. Timing includes construction of those exact
results, not parsing, printing, or the answer check.

The Verin baseline is `74204acb`. The 12-19 sweep did not reach one second
in Mathematica in either family, so the larger sizes use fresh Wolfram
Engine 15.0.0 measurements, not extrapolated reference times. Both sides
use the harness’s warmed operation timers and `nice -n 10`, without
forcing background QoS. Verin samples subtract the instruction-counter
floor. Each row is the median of the timed samples. The slope is a
log–log least-squares fit against matrix dimension on common sizes.
Instruction slopes help distinguish scaling from wall-clock noise; these
fits describe the tested sizes and coefficient distributions, not
asymptotic complexity.

## Changes

- Rational inverses already used integer modular images and exact CRT
  reconstruction. Their batched normalization now finds the common divisor
  of the denominator and numerator product by separating powers of two
  and reducing modulo the odd part without long division. The gcd with
  the odd part is unchanged by multiplication by a power of two. Each
  entry still gets its exact lowest-terms gcd. For a small common factor,
  word remainders and exact division avoid general multiprecision division
  and let reduced denominators be reused.
- Polynomial inverses compute the modular adjugate in one matrix per
  evaluation, share interpolation weights across all matrix entries, and
  pair small images for CRT reconstruction. The degree and coefficient
  bounds still certify exact reconstruction. A coprime image whose
  denominator retains its degree certifies that the primitive numerator
  and denominator are coprime over the rationals. Unsuccessful image
  tests fall back to exact cancellation. The guard still uses the full
  determinant, including factors absent from an individual entry.
- Two rational-image experiments were discarded: blocked inverse panels
  increased instruction counts, and using more 31-bit images with compact
  elimination was approximately flat at 120 and worse at 144. The
  rational speedup comes from normalization, not a changed prime or
  determinant strategy.

## Paired release measurements

At the observed one-second sizes, **rational `n=160` took 0.292 s versus 1.035 s (3.54×)**,
and **polynomial `n=40` took 0.069 s versus 0.943 s (13.66×)**.
Three pairs per dimension; operation order alternated. The answer check
compared every rational entry and, for the polynomial case, every entry at
an exact specialization with Mathematica. The tests separately check an
exact polynomial inverse product and that cancellation preserves the
matrix's original determinant guard.

| Family | Dimension | Verin s | Mathematica s | Verin G instructions | Mathematica G instructions |
|---|---:|---:|---:|---:|---:|
| Rational | 108 | 0.0886 | 0.336 | 1.958 | 8.504 |
| Rational | 120 | 0.1049 | 0.421 | 2.859 | 13.146 |
| Rational | 132 | 0.1474 | 0.461 | 3.806 | 19.675 |
| Rational | 144 | 0.1902 | 0.650 | 5.264 | 28.602 |
| Rational | 152 | 0.2362 | 0.900 | 6.396 | 36.075 |
| Rational | **160** | **0.2922** | **1.035** | **7.678** | **45.090** |
| Rational | 168 | 0.3430 | 1.284 | 9.281 | 56.037 |
| Polynomial | 24 | 0.01084 | 0.105 | 0.193 | 1.412 |
| Polynomial | 28 | 0.02108 | 0.201 | 0.329 | 2.817 |
| Polynomial | 32 | 0.03215 | 0.335 | 0.568 | 5.086 |
| Polynomial | 36 | 0.04446 | 0.570 | 0.863 | 8.784 |
| Polynomial | **40** | **0.06903** | **0.943** | **1.304** | **14.294** |
| Polynomial | 44 | 0.09713 | 1.781 | 1.923 | 22.323 |
| Polynomial | 48 | 0.13783 | 2.314 | 2.723 | 33.861 |

| Family and fit interval | Wall slope (Verin / Mathematica) | Instruction slope (Verin / Mathematica) |
|---|---:|---:|
| Rational, 144–168 (four sizes around 1 s) | **3.86 / 4.26** | **3.67 / 4.36** |
| Polynomial, 40–48 (largest three sizes) | **3.79 / 4.95** | **4.04 / 4.73** |

The polynomial wall slope over the entire measured range is 3.57 / 4.55
(instructions 3.83 / 4.58). The rational wall estimate is more sensitive
to the fit interval: using only 152–168 gives 3.73 / 3.54, and fitting
108–168 gives 3.17 / 3.09. The corresponding instruction slopes are
3.72 / 4.40 and 3.50 / 4.27.

A separate interleaved measurement repeated the rational 144–168 bracket,
with five pairs at 144 and six each at 152, 160, and 168. At 160 the
medians were 0.279 s and 1.090 s (3.91×). The four-size wall slope was
**3.68 / 4.19**, and the instruction slope was **3.66 / 4.35**. On its
largest three sizes, the wall slope was 4.48 / 4.66 and the instruction
slope 3.69 / 4.40. The direction of the instruction result is consistent
across windows and runs; narrow wall fits have substantially more noise.

At common baseline sizes on `74204acb`, Verin rational `n=120` used
3.262 G instructions (now 2.859 G, −12%). Polynomial `n=24` used 0.619 G
(now 0.193 G, −69%), and `n=40` used 3.823 G (now 1.304 G, −66%).
These before/after comparisons use instructions, not unpaired wall times.

## Verification

- Rust: 102 arithmetic, 81 linear-algebra, and 59 C tests passed, plus
  both targeted slow polynomial inverses (the exact product and the
  determinant guard).
- Python: 93 selected inverse and linear-algebra tests passed against the
  rebuilt extension.
- Clippy `--all-targets -- -D warnings` passed for both changed crates;
  `cargo fmt --all --check` passed.

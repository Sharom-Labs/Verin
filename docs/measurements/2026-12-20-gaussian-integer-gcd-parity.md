# Factored Gaussian-integer GCD parity

For two factored polynomials with a shared factor, consider their
cofactors after reduction to Gaussian coefficients. If the cofactors
have the same term `u*t`, where `u` is a Gaussian unit, contain no other
terms involving `t`, and differ elsewhere, they are coprime: a common
divisor divides their nonzero, `t`-free difference and must therefore
be independent of `t`. It then divides `u`. The GCD can keep the shared
factor, including its scalar content, and expand only the result.
The result uses the ordinary Gaussian GCD convention: positive real
part and nonnegative imaginary part in the leading coefficient.
Unproved cases and certificate recording use the ordinary GCD.

## Paired measurements

Release baseline: `61ff2949`. Four alternating process pairs, one
thread, cache off, six post-warm-up samples per process. Counts are
retired instructions after subtraction of the harness floor. Parsing the
input and printing the result are outside the measured region. The
Mathematica values are the stored 15.0.0 medians with cache cleared
before each call. Wall times are supplementary; parity is by instructions.

| Workload | Baseline instructions | Verin instructions | Mathematica instructions | Verin ms | Mathematica ms | Instruction ratio |
|---|---:|---:|---:|---:|---:|---:|
| `TimeGCD_GaussInt.time_op[0]` | 2,458,558 | 232,523 | 1,305,204 | 0.0173 | 0.1420 | 0.178× |
| `TimeGCD_GaussInt.time_op[3]` | 2,628,245 | 237,920 | 1,386,185 | 0.0158 | 0.1565 | 0.172× |
| `TimeGCD_GaussInt.time_op[6]` | 2,646,019 | 239,260 | 1,370,703 | 0.0156 | 0.1325 | 0.175× |
| `TimeExpand.time_expand_nothing_todo[0]` | 9,434 | 9,587 | 25,530 | 0.0007 | 0.0100 | 0.376× |

`expand_nothing_todo` already met parity on the baseline; no expansion
change was needed. Mathematica independently confirmed the expansion
and all three Gaussian GCDs after rotating its result by a unit into
the same leading-coefficient convention. It also checked that each
reported GCD divides both original inputs exactly.

All 47 GCD and expansion workloads agreed before and after the change.
The mixed run put the Gaussian GCD workloads first; the later rational
workloads were also checked in a separate process without the Gaussian
workloads, to distinguish operation costs from process-history effects.
The largest apparent mixed-run increase in this group was 4.0% on the
nonmonic quadratic GCD. In the separate run those cases were flat
(within 0.4%), and none of the five cases checked again in a targeted
pair was slower. The remaining variations were within measurement noise.

Formatting and scoped Clippy passed, along with 308 regular Rust and C
checks, 44 slow Rust checks, and 217 Python checks.

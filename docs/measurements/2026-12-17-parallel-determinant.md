# Parallel multi-modular determinant (2026-12-17)

Branch `parallelism`. Release build, `nice -n 10`, macOS on Apple Silicon.
Script: `cargo run --release -p cedar-linear-algebra --example parallel_determinant -- SIZE LIMBS REPEATS`
(`LIMBS` 0: entries are digits in `-9..=9`; otherwise random integers of that
many 64-bit limbs, either sign). Retired instructions and cycles are the whole
process's (`proc_pid_rusage`), so they **sum over threads**; the best of the
repeats by wall time is shown.

**The machine was loaded throughout** (1-minute load 28 to 38 on 8 cores,
other lanes building, a gate running). Instruction counts are reliable under
load; wall times and cycles are not, and the wall-time speedups below are
**not results** (superlinear "speedups" of 4.4x on 2 threads show the
single-thread runs were preempted or put on efficiency cores). The wall-time
measurement at 1, 2, and 4 threads is **pending a quiet machine** (load
under 4, no `just/gate.py`).

## Single thread: multi-modular against Bareiss (instructions)

| Size | Entries | Primes | Bareiss | Multi-modular | Ratio |
|---:|---|---:|---:|---:|---:|
| 4 | 64-bit | 5 | 73,776 | 329,121 | 4.46 |
| 8 | digits | 1 | 54,590 | 70,738 | 1.30 |
| 8 | 64-bit | 9 | 620,084 | 1,063,177 | 1.71 |
| 12 | 64-bit | 13 | 2,777,846 | 3,036,176 | 1.09 |
| 16 | digits | 2 | 706,906 | 605,592 | 0.86 |
| 20 | 64-bit | 22 | 19,563,351 | 14,681,272 | 0.75 |
| 24 | digits | 2 | 3,675,395 | 1,612,831 | 0.44 |
| 32 | digits | 3 | 13,750,443 | 5,393,990 | 0.39 |
| 40 | 64-bit | 43 | 350,542,767 | 161,607,606 | 0.46 |
| 64 | digits | 7 | 185,300,036 | 89,365,777 | 0.48 |
| 64 | 64-bit | 70 | 2,949,388,545 | 975,979,739 | 0.33 |
| 80 | digits | 8 | 465,714,142 | 195,951,204 | 0.42 |

Cycles (noisy here) cross later than instructions: at size 16 with digits
the multi-modular method took 168,087 cycles against Bareiss's 132,569,
because each modular product is a 128-bit remainder (`Modulus::multiply`),
which runs at a low IPC. From size 20 to 24 both counts favor it, hence
`MULTIMODULAR_MINIMUM_SIZE = 24`. Montgomery or floating-point reduction in
the inner loop would lower the crossover; not tried.

## Overhead of the parallel path (instructions, summed over threads)

| Size, entries | 1 thread | 2 threads | 4 threads |
|---|---:|---:|---:|
| 40, 64-bit (43 primes) | 161,607,606 | 165,059,145 (+2.1%) | 165,614,283 (+2.5%) |
| 64, 64-bit (70 primes) | 975,979,739 | 977,077,724 (+0.1%) | 983,933,340 (+0.8%) |
| 80, digits (8 primes) | 195,951,204 | 196,017,886 (+0.03%) | 196,682,215 (+0.4%) |

The extra work is thread start-up and the chunk counter; the tasks are the
same primes on every thread count.

## Thread start against pool dispatch (wall time, loaded: inconclusive)

Per call, 2,000 calls: starting `n` scoped threads that do nothing, against
sending `n` empty jobs to persistent threads over channels and waiting on a
barrier.

| Workers | Run 1: spawn | Run 1: pool | Run 2: spawn | Run 2: pool |
|---:|---:|---:|---:|---:|
| 1 | 29.2 µs | 9.6 µs | 22.7 µs | 13.2 µs |
| 2 | 79.6 µs | 39.5 µs | 28.6 µs | 39.4 µs |
| 4 | 139.8 µs | 43.4 µs | 66.5 µs | 72.7 µs |

Under this load both are dominated by waiting for a core, and the two runs
disagree; to be repeated on a quiet machine. Either way both are tens of
microseconds, which sets the parallel threshold (`PARALLEL_MINIMUM_MULTIPLICATIONS
= 2^15` row updates, about 6 million instructions, ten times the dearest
dispatch measured).

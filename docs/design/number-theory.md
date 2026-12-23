# Exact number theory

These operations are available in `verin.number_theory` and through the same
declarations in Rust and C. Integer arguments are exact; floats and noninteger
expressions are not rounded. All calls honor the standard resource limits.

| Call | Answer |
|---|---|
| `is_prime(2**89 - 1)` | `True` only with a proof; `False` for a composite; `Unknown` for a probable prime without a proof |
| `next_prime(10**12)` | `1000000000039` |
| `prime_factors(360)` | `{2: 3, 3: 2, 5: 1}` |
| `euler_totient(10**6)` | `400000` |
| `divisor_sum(360)` | `1170` |
| `chinese_remainder([2, 3, 2], moduli=[3, 5, 7])` | `23` |

`is_prime` is false below 2. It uses deterministic word-size primality and,
for supported Mersenne numbers, the Lucas–Lehmer criterion. An arbitrary-size
probable-prime test may prove that a number is composite but cannot establish primality.
`next_prime` cannot skip a probable prime without first proving it composite;
instead it raises `InsufficientEvidence`.

The factorization, totient and divisor sum take positive integers. The
certified factorization routine currently supports inputs below 2^64; larger
inputs raise `InsufficientEvidence`. Rust and C return the factors as ordered
`[prime, exponent]` pairs. Python exposes the same pairs as a dictionary.
The divisor sum itself is not restricted to 64 bits.

Moduli may share factors, but must be positive and pair up with the residues.
`chinese_remainder` gives the least nonnegative representative modulo their
least common multiple, including 0 for the empty system. An inconsistent
system raises `Undefined`; no representative is returned.

# Primitive integer output from lexical order conversion

Shape-position FGLM solves for integer vectors with a common denominator. It used to reduce each output coefficient to a rational, then compute an LCM and clear those denominators again. Building the signed integer row directly and removing its content gives exactly the same primitive row with a positive leading coefficient. During Krylov construction and row elimination the implementation now reuses owned coefficient storage and prepares repeated exact divisions by the same content. The quotient-size limit, cancellation checks and fallback are unchanged.

## Measurements

Three alternating cold Verin release pairs against `47bcdbb4`, with the result cache off; medians exclude setup, formatting and verification. Instructions subtract the counter-read floor. The Mathematica 15.0.0 references are stored medians from a separate run, not new paired samples. Each complete printed Verin answer matched between baseline and candidate in every pair.

| Sweep | Baseline Verin ms | Candidate Verin ms | Candidate instructions | Mathematica ms | Mathematica instructions | Instruction ratio |
|---|---:|---:|---:|---:|---:|---:|
| Katsura lex 2 | 0.201 | 0.113 | 644,937 | 0.327 | 3,285,165 | 0.196× |
| Katsura lex 3 | 0.282 | 0.285 | 2,197,419 | 1.507 | 17,000,285 | 0.129× |
| Katsura lex 4 | 1.730 | 1.383 | 14,987,331 | 10.028 | 134,680,796 | 0.111× |
| Katsura lex 5 | 31.219 | 23.613 | 285,595,586 | 85.616 | 1,253,279,325 | 0.228× |
| Katsura lex 6 | 1,183.321 | 981.033 | 11,560,032,749 | 951.938 | 14,604,803,669 | 0.792× |
| Katsura solve 2 | 0.417 | 0.426 | 3,127,924 | 2.302 | 22,981,628 | 0.136× |
| Katsura solve 3 | 1.424 | 1.415 | 13,531,978 | 5.393 | 69,983,310 | 0.193× |
| Katsura solve 4 | 22.614 | 27.618 | 252,684,186 | 23.547 | 330,455,116 | 0.765× |

The size-6 lexical basis takes about 18% fewer instructions than the same-revision baseline. The candidate had further observed medians of 947 and 1,080 ms; the separately stored Mathematica median lies within that range, so there is no established clock lead. The size-4 solve clock is similarly variable: a second alternating run had medians of 25.074 ms before and 23.526 ms after. The stored Mathematica solve-4 output was not translated in that run, so it is a timing reference only.

Verification: 330 regular and 70 slow tests across `verin-polynomials`, `verin-algebra` and `verin-solving`, plus Clippy for `verin-polynomials` and its targets. The test suites include exact nonmonic lexical relations and the large finite quotient path.

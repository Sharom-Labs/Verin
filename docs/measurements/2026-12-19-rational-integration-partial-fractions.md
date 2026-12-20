# Faster exact integration at simple rational poles

For a proper rational function with a square-free denominator, the general
logarithm path evaluates and interpolates a resultant in the residue
variable, factors that resultant, and takes polynomial GCDs to recover the
logarithm arguments. For a denominator that splits into simple rational
poles, it is cheaper to find the poles and evaluate the residues directly.

The new path first looks for a degree-preserving, completely split image
at a small prime. This only admits a bounded factorization attempt; it
cannot prove that the denominator splits over the rationals. The attempt
uses the existing integer factorizer. Only distinct linear factors whose
product checks against the complete denominator are accepted. At each
pole `r`, the residue is `a(r)/d′(r)`. Equal residues are grouped in one
logarithm, with the same monic argument and branch guard as before. Other
inputs still use the resultant path. Rational polynomial cancellation and
square-free decomposition can now use the existing integer modular GCD;
small and cheaply cancellable sparse pairs stay on the Euclidean path.

## Partial-fraction sweep

The baseline is `88df318f`. The Verin sweep was run in release mode with
caching off, alternating baseline and candidate order across three pairs.
The measurements exclude parsing and formatting, and the counter-read
floor is subtracted. The size-24 baseline uses single cold samples in each
pair; the size-32 baseline uses one cold sample because it takes about two
minutes. The other sides use seven timed samples per pair after warm-up.
Mathematica 15.0.0 times and counts are the stored medians; the kernel was
not rerun. The ratio divides Verin retired instructions by Mathematica
retired instructions.

| Denominator degree | Baseline Verin ms | Changed Verin ms | Mathematica ms | Instruction ratio, baseline → changed |
|---:|---:|---:|---:|---:|
| 2 | 0.08563 | 0.05954 | 1.912 | 0.03854× → 0.03835× |
| 4 | 0.1895 | 0.1953 | 4.491 | 0.05135× → 0.05135× |
| 8 | 3.616 | 0.3490 | 12.99 | 0.2870× → 0.02957× |
| 16 | 341.1 | 0.5990 | 52.30 | 5.489× → 0.01165× |
| 24 | 10,545 | 1.642 | 238.2 | 25.95× → 0.006462× |
| 32 | 121,531 | 2.502 | 1,409 | 74.23× → 0.002321× |

All six results match the baseline exactly, including guards, and all six
passed the stored Mathematica antiderivative check. An independent check
differentiated each candidate result, multiplied by the input denominator,
and compared the resulting numerator coefficient by coefficient over the
rationals. The principal-logarithm guard for each pole was also checked.

Eleven additional rational integration controls, including every size of
the repeated-pole Hermite sweep, matched the baseline. The degree-48
Hermite control went from 39.8 ms to 1.06 ms and from 402 million to 11.2
million instructions. Fifty-five integration benchmark controls over seven
alternating pairs also returned identical results. Their instruction
medians were within 2% except for two trivial results (`0` and `x`) whose
medians differed by fewer than 310 instructions. The largest control
instruction increases outside those two floor-sized results were about 1%.

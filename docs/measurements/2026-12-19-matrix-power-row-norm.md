# Fewer modular images for exact matrix powers

The previous coefficient bound used the largest entry norm for every
entry, then rounded up the bit contribution of each factor before choosing
primes. Instead, each multiplication by the original matrix increases the
maximum entry norm by at most the maximum row sum of entry norms. Compute
the resulting bound exactly and stop once the product of the chosen primes
strictly exceeds twice that bound. Small coefficients still use direct
powering, and a cheap lower bound rules out constructing an estimate that
already exceeds the available modulus. The reconstruction is unchanged.

Counts are paired retired instructions in the operation alone (five process
pairs, three runs per process). Setup and answer checking are outside the
measured region. Stored answers were checked; reference engines were not
rerun. The separate full-corpus A/A calibration is used to check the
per-workload drift as well as the paired spread.

| Workload | Before | After | Before / after |
| --- | ---: | ---: | ---: |
| `TimePow16.time_C[0]` | 3,978,183 | 3,391,435 | 1.17× |
| `TimePow16.time_D[0]` | 4,561,013,630 | 3,990,306,876 | 1.14× |

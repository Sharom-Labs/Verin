# Retired instructions for polynomial arithmetic during integration

Reading a polynomial in a logarithm or another tower generator used
repeated dense convolutions even for powers of individual monomials.
A monomial power now raises the coefficient and multiplies the degree
before allocating the result once. Dense convolution places its first
product in an empty slot without a field addition. Parameter fractions
with denominator one need no normalization; common monomial content
uses one mutable exponent vector. Division by the unit polynomial
returns the unchanged quotient and a zero remainder.

Paired release comparison against `a5a2fdb1`, with five process pairs and
three measured runs per process. Only CAS work is counted. The global A/A
median absolute log ratio was 0.0047. All 39 measured integration answers
remained correct; 30 got faster beyond the noise floor and nine stayed
within it. No reference systems were rerun.

| Workload | Before | After | Change |
| --- | ---: | ---: | ---: |
| Risch 03, automatic, input 2 | 27,676,223 | 15,286,190 | −44.77% |
| Risch 03, explicit Risch, input 2 | 27,666,700 | 15,284,763 | −44.75% |
| Manual polynomial integration, input 2 | 15,577,541 | 8,597,878 | −44.81% |

# One root for moderate-precision binary powers

A positive exact rational raised to a small fraction with denominator
4, 8, or 16 can be evaluated by one Newton root of an exact rational
power. At moderate precision this avoids several interval square-root
calls and a final interval power. At higher precision the square-root
chain remains cheaper and stays in use.

Against `c038cad0`, candidate `4e2ff5da` reduced median retired
instructions for `neighbor_power_real_250` from **632,910 to 365,960
(−42.2%)**. The paired run used seven measured calls per A/B/B/A leg,
one thread, after warm-up. All eight power and cube-root rows in the
comparison enclosed the independent refined references at the requested
precision. The other rows stayed within the instruction noise floor.

# Carrying exact remainders in wide cube-root lifts

At wide precision, the cube-root profile was dominated by large integer
products surrounding the Newton lift. Each lift now uses the previous
prefix's exact remainder and the difference of consecutive cubes to
obtain its deficit without reconstructing the seed's cube. The final
approximate lift uses the existing enclosure error bound.

Against `c038cad0`, candidate `afb31d68` reduced median retired
instructions for `neighbor_cube_root_30000` from **72.66 million to
47.47 million (−34.7%)**. One thread, A/B/B/A with seven measured calls
per leg after warm-up; both builds enclosed the independent refined
reference at each of the four requested precisions. At 50, 250 and
1,000 digits, instruction changes stayed below the noise floor.

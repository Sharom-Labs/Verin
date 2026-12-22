## Next hand-in — Lambert W and Lerch family

- Branch: `lane-b-lambert-lerch-coverage`
- Code commit: `e58a288c` (includes `main` at `dbd05c3c`)
- Scope: principal and two-branch inverse germs, guarded real and disk
  continuity and ray limits, Lerch origin jets and both parameter partials.
  No new public names or catalogue rows.
- Verification: full Python suite passed (2,212 passed, one skipped).
  All 21 Lambert/Lerch cases were below 1 ms on the 5 s capped repeat
  (slowest 0.283 ms); four cases exceeded the target on the first run.
  Scoped Rust and C, all-target warnings-denied Clippy, and
  `cargo fmt --all --check` passed.
- Remaining: see the Lambert/Lerch coverage follow-up below.

## Previous hand-in — polylogarithm family

- Branch: `lane-b-polylog-coverage`
- Code commit: `e2be4f4b` (includes `main` at `1003ce5f`)
- Scope: certified off-disk principal dilogarithm via log coordinates,
  reflection, and inversion; origin jets and integer-order left-hand
  logarithmic jets at one; guarded order partial and finite continuity;
  elementary nonpositive orders on the real no-cut domain and exact
  convergent endpoint specialization. No new public names.
- Verification: full Python suite passed (2,143 passed, one skipped).
  The nine polylog/dilog cases were below 1 ms in the 5 s capped repeat
  (slowest 0.468 ms); four unchanged zeta cases in the shared file exceeded
  that target on the repeat. Scoped Rust and C, all-target warnings-denied
  Clippy for both changed crates, and `cargo fmt --all --check` passed.
- Remaining: see the polylogarithm coverage follow-up below.

## Previous hand-in — elliptic and Jacobi family

- Branch: `lane-b-elliptic-coverage`
- Code commit: `ddcfb20e` (includes `main` at `1003ce5f`)
- Scope: certified complete AGM and real amplitude periods, principal
  complete third-kind value at zero parameter, Jacobi and elliptic
  origin jets, and left-hand complete jets at parameter one. No new
  public names or catalogue rows.
- Verification: the full Python suite passed (2,135 passed, one skipped).
  All 38 elliptic/Jacobi cases were below 1 ms on the family repeat
  (slowest 0.444 ms; 5 s cap); the broader first run had one elliptic
  case above 1 ms. Scoped Rust and C, all-target warnings-denied Clippy
  for the changed crates, and `cargo fmt --all --check` passed.
- Remaining: see the elliptic/Jacobi coverage follow-up below.

## Previous hand-in — Bessel and Airy family

- Branch: `lane-b-bessel-airy-coverage`
- Code commit: `391e92f9` (includes `main` at `cb8a86f4`)
- Scope: certified half-integer cylindrical bases and large-argument
  tails, Airy equation jets and exact initial values, cylindrical Taylor,
  Puiseux and positive-side integer Laurent/log jets, finite limits, and
  exact integer reflection for J. No new public names or catalogue rows.
- Verification: the full Python suite passed (2,117 passed, one skipped).
  The 32 Bessel/Airy cases timed below 1 ms in the final 5 s capped run
  (slowest 0.809 ms). Scoped Rust and C suites passed; BesselSeries and
  Airy passed Lean with warnings denied.

## Previous hand-in — zeta family

- Branch: `lane-b-zeta-coverage`
- Code commit: `f2e36b98` (includes `main` at `cb8a86f4`)
- Scope: Riemann continuation, exact values, finite and ray limits, and
  local Taylor and Laurent series; Hurwitz order-zero and shift-identity
  coverage. No new public names or catalogue rows.
- Verification: the full Python suite passed (2,102 passed, one skipped).
  All 19 cases in the zeta/polylog file were below 1 ms on the repeat
  timing run (slowest 0.717 ms; 5 s cap); two old cases took more than
  1 ms in the first run. Scoped Rust and C tests passed after merging
  main; the tracked zeta Lean checks passed with warnings denied.
- Remaining: numerical evaluation of the order derivative, higher Laurent
  coefficients, and general Hurwitz expansions. See the zeta rows below.

## Previous hand-in — error-function family

- Branch: `lane-b-erf-coverage`
- Code commit: `d8e906a7` (includes `main` at `cb8a86f4`)
- Scope: certified large-argument paths for `erf`, `erfc`, and `erfi`;
  real-ray limits, finite Taylor jets, reflection, and imaginary-argument
  connections. No new public names or catalogue rows.
- Verification: the full suite on the merged code passed (2,089 passed,
  one skipped). All 35 calls were below 1 ms on the precise timing run
  (slowest 0.892 ms; run capped at 5 s). An earlier run had four
  calls at or above 1 ms. Scoped Rust and C tests and warnings-denied
  Lean checks passed on the original family commit.
- Remaining: fail closed if an input box or precision request exceeds the
  certified routes. Complex infinity depends on direction and is not a
  single limit. See the coverage table and family note below.

## Special-function coverage audit — baseline

Baseline: `72c4a667`, against `docs/design/special-functions.md` and the delegated Lambert W contract. Audit covers every name in `verin.special`, plus Lambert W; excluded proposals are listed separately. The legacy internal `gamma` head is not an additional `verin.special` export: its exact constructor is not wired to `gamma_function` at this baseline. Ordinary elementary functions listed only to distinguish the namespace are not special-function entries.

**How to read:** Numeric lists the certified route and uncovered arguments (all routes can also fail for accuracy or budget; limits below describe internal evaluation, not a promise for a user precision request). At a pole or ambiguous cut no finite enclosure is claimed. Derivatives list implemented partials; other continuous partials are gaps, and discrete arguments are not differentiable parameters. `—` = no dedicated route found, not that a general elementary expansion/limit cannot succeed. `built` = exact construction factors through existing expression algorithms. `R` = registered text form, round trip not yet audited across signatures/values; `RT` = at least one explicit public round-trip regression, not exhaustion. Exact values mean symbolic construction, not numerical recognition. A recurrence used solely inside an enclosure or derivative is not counted as symbolic simplification. All branch/pole entries summarize the design; discrepancies with enforcement are gaps.

| Function | Guaranteed enclosure and gaps | Derivatives | Series at 0 / singular points | Limits | Exact special values | Branch/pole contract | Print/parse | Symbolic simplification |
|---|---|---|---|---|---|---|---|---|
| `gamma_function` | Complex shifted Stirling, including negative reals; >512 work bits or >1024 shifts declined | z, pole-guarded | — / no Laurent at nonpositive integers | — | None at approved head; small positive integer/half-integer only in legacy `gamma` | Meromorphic; simple poles at nonpositive integers | R | No recurrence/reflection at approved head |
| `log_gamma` | Same shift/precision limits on slit plane, no cut boxes | z, slit-guarded | — / no logarithmic expansion at endpoints | — | 1 and 2 numeric only | Analytic log of Γ, slit (−∞,0]; not principal log of Γ | R | No recurrence |
| `polygamma` | Complex shifted derivative, same work limits; exact n=0…64 only | x; n discrete | — / no Laurent | — | 1 and −1/2 numeric only | Poles at nonpositive integers; n nonnegative integer | R | No recurrence/reflection |
| `gamma_lower` | Principal-power series and positive-shape origin; cut boxes/unsupported shape or accuracy declined, no general negative-real continuation outside applicable integer cases | x at fixed shape; s missing | — / no Puiseux/Laurent | — | Endpoint evaluated numerically | x slit (−∞,0] generally; positive integer shape removes x cut mathematically; shape poles at nonpositive integers | R | No finite integer shape form or complement identity |
| `gamma_upper` | Finite formula for integer shape 1…128; otherwise short certified segments, bounded tail, positive-real-part shape at origin; no other cut/uncertain or over-budget boxes | x at fixed shape; s missing | — / no Puiseux/logarithmic expansion | — | Endpoint evaluated numerically | Principal x slit generally; entire x at positive integer shape; no shape poles off x cut | R | Integer recurrence only numerical |
| `error_function` | Entire Taylor/fixed-point routes; large/cancelling real or complex values may exceed Taylor bounds; no complex asymptotic route | z, entire | — / no finite singularity | Finite continuity; missing real infinities | 0 | Entire | R | No oddness/reflection |
| `complementary_error_function` | Taylor and positive real asymptotic tail; no general complex tail or reliable large negative-tail route | z, entire | — / no finite singularity | Finite continuity; missing real infinities | 1 at 0 | Entire | R | No complement/reflection |
| `imaginary_error_function` | Entire Taylor; no large real/complex asymptotic route | z, entire | — / no finite singularity | Finite continuity; missing real infinities | 0 | Entire | R | No oddness or imaginary-argument connection |
| `zeta_function(s)` | Euler–Maclaurin; Re(s)<−64, >512 work bits and insufficient tail precision declined | Formal s partial, no certified derivative evaluator | — / no Laurent at 1 | — | No symbolic special values | Simple pole at 1, no cut | R | No reflection or trivial-zero rule |
| `zeta_function(s, a=)` | Euler–Maclaurin for Re(a)>0 with same s/precision gaps; left half-plane excluded by design | Formal s; guarded a including removable s=0 | — / no Laurent at 1 | — | ζ(0,a) numerical | Same s pole, Re(a)>0 contract | R | a=1 collapses to Riemann; no shift recurrence |
| `bessel_first_kind` | Principal power×0F1; integer orders avoid cut where entire; no general large-argument asymptotics, unresolved order/cut/series boxes declined | x fixed order, split integer and principal cases; order missing | — / no general Puiseux | — | Integer origin numeric only | Noninteger principal x cut (−∞,0]; integer order removes cut | R | No order recurrence/reflection or half-integer elementary form |
| `bessel_second_kind` | Principal connection; exact integer series/recurrence for \|n\|≤64; no general large-argument or uncertain integer-order route | x fixed order; order missing | — / no logarithmic/Puiseux expansion | — | — | Principal x slit, origin singular in implemented rule | R | Connections/recurrence numeric only |
| `modified_bessel_first_kind` | Modified 0F1, same principal/entire split and large-argument/order gaps as J | x fixed order; order missing | — / no general Puiseux | — | Integer origin numeric only | Noninteger principal x slit; integer order entire in x | R | No half-integer elementary form or order reduction |
| `modified_bessel_second_kind` | Principal connection and integer series/recurrence for \|n\|≤64; no asymptotic tail for large positive x or uncertain integer-order route | x fixed order; order missing | — / no logarithmic/Puiseux expansion | — | — | Principal x slit, origin singular in implemented rule | R | No half-integer exponential form |
| `airy_ai` | Paired entire series; no asymptotic route for large arguments or small decaying tails | x | — / no finite singularity | — | Ai(0), Ai′(0) numeric only | Entire | R | No Airy ODE reduction/connection rule |
| `airy_bi` | Paired entire series with the same scope; no large-argument asymptotic route | x | — / no finite singularity | — | Bi(0), Bi′(0) numeric only | Entire | R | No Airy ODE reduction/connection rule |
| `hankel_first_kind` | J+iY with their common certified domains; no asymptotic route, integer Y caps inherited | x fixed order; order missing | — / no logarithmic/Puiseux expansion | — | — | Principal cylinder cuts and origin exclusion | R | J+iY only numerical |
| `hankel_second_kind` | J−iY with same gaps | x fixed order; order missing | — / no logarithmic/Puiseux expansion | — | — | Same principal cut/exclusion | R | J−iY only numerical |
| `spherical_bessel_first_kind` | Integer n=0…64 direct 0F1; other orders via principal cylindrical scale away from unresolved cuts/zero; magnitude/precision caps | x fixed order; order missing | — / no principal Puiseux expansion | — | Integer origin numerical only | Principal cylindrical×square-root normalization, integer removable cut | R | No elementary integer bases |
| `spherical_bessel_second_kind` | Integer n=0…64 elementary recurrence; otherwise principal cylindrical scale off unresolved cuts/zero | x fixed order; order missing | — / no Laurent/Puiseux expansion | — | — | Principal normalization; integer pole at 0 | R | Elementary recurrence only numerical |
| `elliptic_integral_first_kind` | Complete disk or real m≤−1 transform; incomplete central strip with strict \|sin²φ\|, \|m sin²φ\|<1; missing other principal boxes and real periods | Complete m on disk, incomplete φ at fixed m; incomplete m missing | — / complete divergence at m=1 numeric error | — | No exact m=0 simplification | Principal parameter/radicand cuts; m=1 complete diverges | RT | Canonicalizes modulus k to m=k²; no period/connection rule |
| `elliptic_integral_second_kind` | Same disks/real transform, complete m=1 endpoint; other principal boxes and real periods missing | Complete m and incomplete φ; incomplete m missing | — / no m=1 logarithmic expansion | — | Complete m=1 only numeric | Principal cuts, complete m=1 finite endpoint | R | Modulus canonicalization only |
| `elliptic_integral_third_kind` | Adds strict disk \|n\|<1 complete or \|n sin²φ\|<1 incomplete; missing other off-cut boxes/real periods | Incomplete φ at fixed m,n; complete m,n and incomplete m,n missing | — / no characteristic or parameter singular expansions | — | — | Extra characteristic cut and n=1 complete singularity | RT | Modulus canonicalization only |
| `jacobi_sn` | Real x, real 0≤m≤1 only; complex argument/parameter and other real parameter regions not enclosed | x on certified real branch; m missing | — / no pole series | — | Endpoints numeric | Meromorphic complex argument; real endpoints regular | R | Modulus canonicalization only |
| `jacobi_cn` | Same real-only domain | x on real branch; m missing | — / no pole series | — | Endpoints numeric | Meromorphic complex argument | R | Modulus canonicalization only |
| `jacobi_dn` | Same real-only domain | x on real branch; m missing | — / no pole series | — | Endpoints numeric | Meromorphic complex argument | R | Modulus canonicalization only |
| `jacobi_amplitude` | Same real-only domain with unwrapped amplitude; no global complex inverse selected | x on real branch; m missing | — / no branch expansion | — | Endpoints numeric | Local complex inverse from 0; no global single-valued inverse | R | Modulus canonicalization only |
| `polylog` | Defining disk, orders 0/1 off certified slit, ±1 special routes (1 needs Re(s)>1); general outside disk not enclosed; work/order caps | z fixed order including 0; s missing | — / no expansion at 1 | — | 0 and convergent unit endpoint numeric only | [1,∞) slit, convergent endpoint allowed | R | No elementary exact orders or inversion identity |
| `lambert_w` | Two real inverse branches only; no complex boxes or other branch evaluations; nonreal branches remain symbolic by delegated design | z on open real branches; k discrete | — / no branch-point Puiseux or W₋₁ logarithmic series | — | W₀(0), W₀(e), W₀/W₋₁(−1/e) | Per-branch cuts per elementary design; −1/e meeting point, nonprincipal zero singular | R | Exact cases; no general inverse cancellation rule |
| `chebyshev_first_kind` | Built for nonnegative integer degree and both x domains; unrepresentable expansion indices stay symbolic except x=±1 | Built x; degree discrete | Built polynomial / none | Built | All supported exact inputs; ±1 any nonnegative degree | Entire polynomial; unsupported degree stays named | R/built | Exact recurrence construction |
| `chebyshev_second_kind` | Same coverage and index exceptions | Built x; degree discrete | Built / none | Built | Exact polynomial; ±1 any degree | Entire polynomial | R/built | Exact recurrence construction |
| `hermite_physicists` | Built for supported degrees; unrepresentable expansion indices stay named | Built x; degree discrete | Built / none | Built | Exact polynomial | Entire polynomial | R/built | Exact recurrence construction |
| `hermite_probabilists` | Same degree scope | Built x; degree discrete | Built / none | Built | Exact polynomial | Entire polynomial | R/built | Exact recurrence construction |
| `legendre` | Built for supported degrees, any scalar x | Built x; degree discrete | Built / none | Built | Exact polynomial | Entire polynomial | R/built | Exact coefficient sum |
| `associated_legendre` | Built for supported degree/order via exact polynomial and principal power; not across unresolved odd-order cut boxes | Built x off cut; degree/order and phase discrete | Built where power rules apply; branch endpoints ±1 need audit | Built where branch rules apply; endpoint gap audit | Exact polynomial factor and endpoint limits; factorial ratio | Ferrers on real interval, odd order principal root gives cuts; no parameter poles in supported range | R/built; bool round trip not yet audited | Exact signed phase and factorial normalization |
| `laguerre` | Built for supported degrees, complex x and alpha via polynomial | Built x, alpha; degree discrete | Built / none | Built | Exact polynomial incl. alpha=0 | Entire x and shape; no spurious shape pole | R/built | Generalized binomial construction |
| `gegenbauer` | Built for supported degrees, complex x and alpha | Built x, alpha; degree discrete | Built / none | Built | Exact polynomial incl. alpha=0 | Entire x and shape | R/built | Rising-factorial construction |
| `jacobi_polynomial` | Built for supported degrees, complex x and shapes | Built x, alpha, beta; degree discrete | Built / none | Built | Exact polynomial incl. degenerate shapes | Entire x and shapes | R/built | Generalized binomial construction |
| `spherical_harmonic` | Built for supported integer degree/order and both angles; ordinary certified elementary evaluator | Built polar/azimuth; degree/order discrete | Built where components expand / no finite angle pole | Built | Exact angular expression | Signed harmonic normalization; entire angle formula, polar interval agrees with Ferrers | R/built | Exact angular separation and normalization |
| `bernoulli_polynomial` | Built for supported degrees, complex x | Built x; degree discrete | Built / none | Built | Exact polynomial, B₁(x)=x−1/2 | Entire polynomial | R/built | Exact Bernoulli recurrence construction |
| `beta_function` | Certified gamma quotient on regular boxes, zero when only denominator has a pole; no singular-intersection values; gamma shift and precision limits | a,b where all gamma factors regular; missing on removable sum hyperplanes | — / no parameter Laurent expansions | — | No symbolic exact cases | Meromorphic; numerator poles and intersection ambiguity; no cut | R | No symmetry or contiguous identities |
| `beta_incomplete` | Real positive shapes and 0≤x≤1; no complex boxes or other regular continuations | x on open real branch; alpha,beta missing | — / no endpoint expansions | — | Endpoints numeric | Principal cuts at ≤0 and ≥1; possible alpha poles | R | Complement transform only numeric |
| `beta_incomplete_regularized` | Same real region; no certified parameter-pole cancellation or complex continuation | x on open real branch; alpha,beta missing | — / no endpoint expansions | — | 0 and 1 numerical | Same principal cuts and parameter cancellation requirement | R | Complement transform only numeric |
| `lerch_transcendent` | \|z\|<1, Re(a)>0; no other argument/shift regions, work caps | z in disk at fixed s,a; s,a missing | — / no z=1 or shift singular expansions | — | — | Principal z slit [1,∞); a slit (−∞,0], poles or branch singularities at a=−n | R | No z=0, a=1, or shift identity |
| `hypergeometric` | Certified defining series/termination; no general p=q+1 continuation outside disk, no nonterminating p>q+1, list/precision caps and unresolved lower poles | z on series domain; upper/lower partials missing | — / no expansions at 1 or infinity | — | No symbolic termination cases | Principal [1,∞) for p=q+1; lower nonpositive integer poles except cancellation before first bad term | R; grouped round trip needs audit | No parameter cancellation or reductions |
| `appell_f1` | Certified bidisk and termination routes; no off-disk continuation, unresolved lower poles declined | x,y on series domain; upper/upper_per_variable/lower missing | — / no edge or singular-locus expansions | — | — | Principal argument cuts, lower parameter poles except termination | R; grouped round trip needs audit | No x/y swap or degenerate reductions |
| `exponential_integral` | Principal slit series, exact real negative principal value; no general large-complex asymptotic route, ambiguous cut boxes declined | z on real nonzero path or principal slit | — / no log expansion at 0 | — | — | Nonpositive-real slit; real principal value on negative axis; log singularity at zero | R | No connection rules |
| `generalized_exponential_integral` | Upper gamma times principal power; integer nonpositive order can cross cut, finite at 0 if Re(n)>1; caps inherited, other cut boxes declined | z at fixed n, guarded; order missing | — / no log/pole/Puiseux expansions | — | Endpoint evaluates numerically | Principal slit, removable for nonpositive integer order off zero | R | No symbolic finite nonpositive-order formula |
| `logarithmic_integral` | Certified composition; x=0 exact real, real principal values for x>0 except 1; no negative-real boundary selection or large asymptotic branch | z on selected branch | — / no endpoint log/asymptotic expansion | — | li(0)=0 | Slit (−∞,1]; logarithmic singularity at 1 | R | Composition only numeric |
| `sine_integral` | Entire series with magnitude/work caps; no oscillatory tail route | z incl. 0 | — / no finite singularity | Finite continuity; no infinite tail | 0 | Entire | R | No oddness |
| `cosine_integral` | Principal logarithm+series; no general cut values or oscillatory tail | z on branch | — / no log expansion at 0 | — | — | Log singularity at zero; principal cut | R | No connection identities |
| `hyperbolic_sine_integral` | Entire series with work caps; no asymptotic route | z incl. 0 | — / no finite singularity | Finite continuity; no infinite tail | 0 | Entire | R | No oddness or connection to Si |
| `hyperbolic_cosine_integral` | Principal logarithm+series with work caps; no large-argument tail | z on branch | — / no log expansion at 0 | — | — | Log singularity at zero; principal cut | R | No connection identities |
| `fresnel_sine` | Entire series with work caps; no oscillatory/asymptotic tail | z | — / no finite singularity | Finite continuity; no infinite tail | 0 | Entire; π/2 convention | R | No oddness/erf connection |
| `fresnel_cosine` | Entire series with work caps; no oscillatory/asymptotic tail | z | — / no finite singularity | Finite continuity; no infinite tail | 0 | Entire; π/2 convention | R | No oddness/erf connection |

Meijer G, Marcum Q, and both Mathieu functions are excluded (not implementation gaps to take on). No new public names proposed. Whole-domain certification is not synonymous with returning an enclosure over a box containing a pole or mixing opposite branch values. Items outside an explicitly approved branch (for example Re(a)≤0 for Hurwitz zeta or nonreal Lambert W branches under the delegated design) should not be assigned a branch silently.

### Coverage progress: complete gamma and text audit

- Public text probe: 60 successful symbolic print/parse cases, including
  every `verin.special` export, both real Lambert W branches, the complete
  and incomplete elliptic signatures, and both associated Legendre phase
  choices. This checks representative forms, not every concrete argument
  expression or declaration environment. Probe and output are under
  `target/special-functions/special-roundtrip*`.
- Complete gamma development commit `73e5f3fd`: exact values and proven
  contractions under the approved head; signed real pole limits and
  regular finite limits; rational-center jets, Laurent expansion at
  supported nonpositive integer centers, and the right logarithmic germ
  of `log_gamma` at zero. The reflected enclosure reaches past the shift
  limit for gamma without making that promise for log gamma or polygamma.
  The full Python suite on this intermediate commit passed (1955 passed,
  1 skipped); the complete-gamma tests and Lean proofs passed. This is a
  development checkpoint, not the gamma-family hand-in. Shape derivatives,
  noninteger incomplete-gamma expansions and large-domain cases are still
  open; the baseline rows are not marked complete.

### Gamma-family follow-up

| Head | Added after baseline | Still uncovered |
|---|---|---|
| `gamma_function` | Half-integer/integer values, guarded recurrence and reflection, positive-ray infinity, signed pole limits, Taylor/Laurent jets, far-left numeric reflection | Precision cap and unresolved input boxes; Laurent centers outside the supported shift bound |
| `log_gamma` | Values at 1 and 2, guarded shift, right-side logarithmic expansion at 0, positive-ray infinity, and unwrapped numeric reflection far to the left, above and below the negative cut | On-cut values are excluded; neighborhoods of the other cut endpoints and limits along their complex approaches are not expanded; precision cap remains |
| `polygamma` | Guarded shift for series, supported-center Laurent and Taylor jets, far-left numeric reflection for supported orders | Numeric order cap, exact special values and parameter-dependent limits |
| `gamma_lower` | Exact convergent endpoint, fixed or coupled argument/shape derivatives off the slit and shape poles, positive-tail limit, integer Taylor and right rational-shape Puiseux jets; certified right-tail complement | Branch cuts that are not removed by integer shape; regular argument series away from the origin, shape-pole expansions and general symbolic transformations |
| `gamma_upper` | Same endpoint, derivatives, origin jets and tail limit; bounded right-half-plane expansion, near-origin complement and positive-real half-shape connection | Shape partial at removable shape singularities, logarithmic/polar origin germs at nonpositive integer shape, other regular argument series; unresolved boxes outside the available routes |

The right-tail error is bounded before multiplying by the exponentially small
scale; an asymptotic series alone does not certify an enclosure. Each numeric
route may still decline at work limits or when its ball cannot certify the
requested accuracy. No new operation name, integration rule, or generated
operation binding is part of this change.

Verification for this checkpoint: the entire Python suite passed (1,977
passed, 1 skipped); all 63 gamma-family Python cases ran in under 1 ms
apiece with the timing run capped at 5 s. Scoped Rust and C tests,
warnings-denied Clippy, and both gamma rule modules in Lean also passed.
This checkpoint does not close the gaps in the last column.

### Error-function family follow-up

| Heads | Added after baseline | Remaining boundary |
|---|---|---|
| `error_function`, `complementary_error_function`, `imaginary_error_function` | Certified large arguments along horizontal and nearly vertical rays; reflection and imaginary-argument connections; finite Taylor jets including at zero; signed limits on both real rays | Entire at all finite points, so no finite pole or branch series. Direction-dependent behavior at infinity is not a global complex limit. Very high work requests and boxes too wide for either enclosure method still decline. |

The extreme-value regressions use 130-bit dyadic references computed
independently at 100 decimal digits. This keeps the input reference exact
without making the tests spend time materializing very large powers of ten.
The whole Python suite passed (1,990 passed, 1 skipped). The special-function
file passed its capped timing run with no case reaching 1 ms. The Lean
normalizations, rotations and limits passed warnings-denied checking.


### Zeta follow-up

| Head | Added after baseline | Still uncovered |
|---|---|---|
| `zeta_function(s)` | Exact negative even zeros, bounded integer Bernoulli values, certified functional equation on the far left, regular Taylor jets including the exact slope at zero, pole residue and Laurent constant with signed real limits, and the positive-real infinity limit | The `s` derivatives other than the exact zero slope remain formal; Laurent coefficients above the constant and boxes that outgrow the enclosure budgets remain uncovered |
| `zeta_function(s, a=)` | Exact order-zero on the positive real shift, Riemann specialization at one, certified shift-identity and text round-trip regressions | Only `Re(a)>0` is in the contract; Euler–Maclaurin work limits remain on that half-plane. The `s` partial is formal, and general Hurwitz Taylor and Laurent jets and explicit symbolic shift reductions remain uncovered |

Far-left enclosures multiply the analytic functional-equation factors,
without dividing by a trigonometric factor at its zeros. The right-tail
shortcut uses an integral test for the omitted Dirichlet series, not a
comparison to an unproved approximation.

### Bessel and Airy follow-up

| Heads | Added after baseline | Still uncovered |
|---|---|---|
| `bessel_first_kind`, `modified_bessel_first_kind` | Certified elementary half-integer enclosures, large positive-axis J, rational-order origin germs, regular finite limits. J additionally has exact integer reflection and origin values. | Varying order, general complex tails, larger work limits; symbolic half-integer forms are not exposed as simplifications. |
| `bessel_second_kind`, `modified_bessel_second_kind` | Certified half-integer bases, large positive-axis Y, certified K across supported right-half-plane and near-imaginary sectors, regular finite limits, and positive-side integer Laurent/logarithmic jets. | Varying order, noninteger origin jets and unsupported sectors/order boxes. The principal origin remains excluded even when a one-sided limit is finite. |
| `hankel_first_kind`, `hankel_second_kind` | Certified outgoing rotation from K near the positive axis (incoming by conjugation for real arguments); regular finite limits. | General incoming and outgoing sectors, order derivatives, origin jets. |
| `spherical_bessel_first_kind`, `spherical_bessel_second_kind` | Regular finite limits, including across the negative axis for the integer extensions. | General origin jets, order derivatives, broader enclosures and symbolic elementary reductions. |
| `airy_ai`, `airy_bi` | Exact values at zero, Taylor jets from the Airy equation, regular finite limits, and a certified decaying Ai tail in the right sector. | Ai outside covered sectors, Bi large-argument tails, and directional asymptotic limits. Neither function has a finite singularity. |

The K tail uses the integrated Taylor remainder with a certified
sector-dependent bound, not a convergent-asymptotic-series assumption.
The Y/K logarithmic jets use the integer-order expansions (DLMF 10.8.1
and 10.31.1), retaining the logarithm in the remainder when needed.

### Elliptic and Jacobi follow-up

| Heads | Added after baseline | Still uncovered |
|---|---|---|
| `elliptic_integral_first_kind`, `elliptic_integral_second_kind` | Certified AGM on real m<1 with bounded tail; oriented, noncentral real amplitudes on the no-cut domain; local origin moments; left-hand Frobenius and logarithmic germs at m=1 | Complex boxes outside the central convergence disks, incomplete parameter partials, regular nonzero finite-point series and explicit finite limits |
| `elliptic_integral_third_kind` | Real periods on the no-cut domain; exact-parameter m=0 principal-root enclosure (including complex n off the characteristic cut); origin amplitude series | Other off-cut complex boxes outside the central disks, characteristic and parameter partials, and singularity series or limits |
| `jacobi_sn`, `jacobi_cn`, `jacobi_dn`, `jacobi_amplitude` | Common origin series from the coupled differential equations at supported rational parameters | Numeric complex continuation and real parameters outside 0≤m≤1 are excluded by the current design; varying parameter, nonzero centers, finite and asymptotic limits remain uncovered |

The AGM tail is bounded using contraction of the arithmetic/geometric mean
interval; real amplitude continuation uses the integral period and a local
kernel away from the turning-point singularity. The stored references include
noncentral first-, second-, and third-kind values and the complex
zero-parameter third-kind root. Legendre's relation cross-checks the complete
real enclosures. A noncentral zero of sin is not treated as zero amplitude
in a local series. No new public names.

### Polylogarithm follow-up

| Head | Added after baseline | Still uncovered |
|---|---|---|
| `polylog` | Off-disk numerical continuation at order two; origin series with bounded (possibly varying) order; left logarithmic jets at one for small positive integer orders; finite limits by off-cut continuity; formal order partial with both chain-rule terms; guarded exact orders −16…1 and convergent endpoint zeta connection | Noninteger-order continuation outside the defining disk, numeric order derivatives, general complex or noninteger-order singular germs, and nonfinite limits; any uncertain cut or unresolved precision still declines |

The dilogarithm log-coordinate series widens both components by a
geometric Bernoulli majorant before reflection or inversion. Stored
complex references and a duplication identity independently check the
principal enclosures.

### Lambert W and Lerch follow-up

| Head | Added after baseline | Still uncovered |
|---|---|---|
| `lambert_w` | Exact principal Taylor jet at zero via Lagrange inversion; signed local square-root jets at the real meeting point; interior real continuity, positive principal infinity and lower-branch negative divergence at zero from the left | The lower-branch logarithmic/iterated-log germ at zero, regular nonzero Taylor jets and inverse-composition simplifications. Other branch enclosures are outside the currently approved real-branch implementation. |
| `lerch_transcendent` | Origin jets with a certified positive shift center; disk-chart finite continuity; exact shift partial and formal order partial, both with chain rule | The numerical order partial, other argument centers and singular jets, and exact reductions at special orders or shifts; the numeric contract remains the open disk and positive real part of the shift. |

Stored references and the forward-map identity continue to check the two
real Lambert enclosures. The branch-point tests check opposite inverse
slopes; the lower-branch limit additionally verifies the sign of approach
before assigning a divergent value. No new public names.

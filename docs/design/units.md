# Units (as built for the bones)

The approved design is the symrs units design (approved 2026-12-11, in the
symrs repository: `docs/design/units.md`, tracker T0563): dimensions,
dimension systems, quantity kinds, units, and unit systems, with quantities as
ordinary expressions. This page records what the Verin bones build of it, and
where Verin's own approved designs changed how. Every name below that the
symrs design did not approve is a proposal, listed in
[open questions](open-questions.md#units-2026-12-17).

Scope ([scope](scope.md)): the units core as the first plug-in crate, never in
the kernel: dimensions with rational exponents as a build-time fact, quantity
arithmetic with dimension checks at construction, SI base and common derived
units, `quantity=` on `Symbol`, and `.convert_units` within SI.

## How it plugs in

`verin-units` registers through `RegistryBuilder` like any area. The kernel
knows nothing about units; it changed in one generic way (its own commit):
a contains bit, `HAS_SLOT_VALUE`, so registered slot hooks run only on
symbols and on nodes below which some slot value exists (see "Speed").

- **A fact slot, `dimension`.** Every node that contains a unit or a
  `quantity=` symbol gets its dimension when it is built; every other node has
  no slot value. The slot hook raises when dimensions don't fit, so
  `kg + m` is an error at construction (errors, not warnings).
  *Why a slot and not a kernel bit:* the symrs design put a units bit into
  the kernel's child-flag pass. Verin's architecture keeps units out of the
  kernel and gives plug-ins registered fact slots for exactly this, so the
  slot is the Verin-consistent option (recorded as a conflict). Unit-free
  work pays one bit test per new node (see "Speed").
- **Unit atoms are calls `Unit(code)`** of a function the crate registers: a
  positive real constant (so `sqrt(m²) = m` and `0·kg = 0` by the ordinary
  rules), marked total, whose facts rule writes its dimension into the slot.
  The code is the catalogue position times 32 plus the prefix slot; the
  catalogue is append-only, so codes are stable in saved work. The head is
  capitalized like the set heads, so a variable called `unit` in parsed text
  stays a variable.
- **Kinds are sets.** `Quantities(kind, values)` is the set of quantities of a
  kind whose value in coherent SI units lies in `values`. A `quantity=` symbol
  is a symbol whose domain is that set, which is Verin's (and Lean's) reading
  of a symbol: a variable plus a membership hypothesis, `m ∈ masses`. So
  `quantity=` needed no new symbol field, one name keeps one kind (another
  kind is a `NameConflict`, as another domain is), and the C API makes
  quantity symbols with `verin_symbol` and a domain. `Quantities(kind)` takes
  the kind's default values (non-negative for mass, absolute temperature,
  amount of substance, and luminous intensity; the reals otherwise, as
  approved); `Quantities(kind_set, values)` narrows them, which is how
  `quantity=` combines with `domain=`. Members' facts come from the values
  (a mass is non-negative and real), never integrality: `n·kg` is not an
  integer for an integer `n`. The sets crate reads them through a new
  property, `member_facts_from`, by which a crate that registers its own set
  function names a set whose members' facts its members share.

## The rules at construction

| Function | Rule |
|---|---|
| sum, piecewise values | every term has one dimension and compatible kinds; a unit-free term is dimensionless (so `x·m + x` raises: a symbol without `quantity=` is a plain number, as approved) |
| product | dimensions multiply |
| power | a base with a dimension takes only a rational exponent (`m^(3/2)` is fine, `m^n` raises); exponents are dimensionless |
| `=`, `≠`, `<`, `≤`, `>`, `≥` | both sides have one dimension; the integer 0 fits any (`m > 0`) |
| `abs`, `conjugate`, `real_part`, `imaginary_part`, `hold` | keep their argument's dimension |
| `∈`, logic, quantifiers, tuples, solution sets, `sign` and `phase` | carry no dimension |
| unevaluated `integral(f, x)` | has the dimension of `f` times the dimension of `x` |
| every other function (`exp`, `sin`, `log`, ...) | dimensionless arguments only; `sin(m/km)` is fine |
| `f(t)` for an undefined `f` | may take quantities; its value counts as dimensionless (conservative: `f(t) + t` raises until functions can declare a quantity) |

Exponents are exact twelfths, packed into the slot's 64 bits (nine bits per
base dimension), which covers halves, thirds, and quarters up to ±21. Anything
else raises rather than rounding.

A difference of equal quantities that cancels (`3·kg - 3·kg`) is the integer
0, which has no dimension: zero fits everything, as in every units system.

## The catalogue

SI Brochure, 9th edition: the seven base units (the kilogram as the coherent
mass unit, the gram taking every other prefix), the 22 derived units with
special names (the degree Celsius as an offset scale), all 24 prefixes
(including the 2022 ones), and the accepted units of table 8 with exact
scales: minute, hour, day, astronomical unit (IAU 2012, exact), degree,
arcminute, arcsecond, hectare, litre, tonne, dalton (measured: no exact
scale, so it never converts), and electronvolt (exact since 2019). Also
`percent` (a plain ratio, as approved) and `cycle` (exactly 2π rad, as
approved). Bel, decibel, and neper are refused as factors (logarithmic units
are stage 2). Names are the unit symbols; `μ` is the micro prefix and the
micro sign `µ` reads as it; `ohm`, `degree`, `arcminute`, `arcsecond`,
`celsius` are spelled out (proposed).

Angles are their own kind (approved): rad and sr stay atoms when a value is
written in coherent units, so Hz never converts to rad/s; an explicit
`cycle` supplies 2π. Hz and Bq, and Gy and Sv, share dimensions but never
convert into each other.

## Conversion

`e.convert_units(target)` (approved) writes both sides in coherent SI units
(each unit atom replaced by its exact scale times base units), divides, and
returns the exact coefficient times `target`, which must be a product of
units. `(36·km/(3600·s)).convert_units(m/s)` is `10·m/s`. It raises across
dimensions, between angles and plain numbers, between known kinds that share a
dimension, and for measured scales. A `quantity=` symbol converts by its kind:
a mass `m` in grams is `1000·m/kg·g`. Terms of a sum are reduced to scalar
readings before the target is factored back in, so the result can be a
factored expression rather than a syntactically identical sum.

`e.convert_units(units.si)` selects coherent SI units. Named kinds use their
coherent unit when one exists (Hz, Bq, Gy, Sv, J, and so on); torque uses N·m,
angular frequency uses rad/s, and other dimensions use coherent base-unit
products. A pure ratio becomes a number. A conversion to a product of units
keeps a known kind, even if that product alone would be ambiguous.

Energy and torque cannot be added or converted into one another. A product
such as `N * m` has the right dimension, but does not imply either kind;
`(N * m).as_kind(units.torque)` declares it without changing its value. This
also works for the existing same-dimension groups (Hz/Bq and Gy/Sv).

**Certification.** `convert_units` declares the claim `equivalence` and the
certificate kind `unit_conversion`. Its checker reads both sides as exact
monomials (a rational coefficient times atoms to rational powers, every unit
expanded from the catalogue with its prefix as a power of ten) without
building any expression. The extracted reader proves equality and definedness
when it returns a match (`VerinProved`). It distributes fractional powers
only across nonnegative factors, and declines when a negative power could
have a zero base. Sums, opaque calls, and scales the reader cannot represent
exactly also give `Unsupported`. System targets, kind annotations, and affine
display may give `Unsupported`; none gains stronger evidence from this build.

The Lean theorem uses the catalogue equations (including the positivity of
the base-unit axes and π) and the adapter's expression and sign facts as
hypotheses. The adapter separately checks that the remaining units have the
requested target form; that check is outside the monomial equality proof.

## Text, code, and LaTeX

The one-line form puts units in brackets, the approved text syntax, so it
parses back: `3 [m·kg/s²]`, `x - 1/2 [μm]`, `[1/s]`. Inside brackets the
parser reads names as units only (through the `unit` operation), so a symbol
called `m` never hides the metre: `m [m]` is the symbol times the metre.
Products in brackets are written with `·`, `*`, `/`, or a space, with `^` or
superscript powers. The code form names units by their Python home,
`units.si.kg`; LaTeX sets them upright, `\mathrm{kg}`. The printers look for
units only when the printed expression's root carries `HAS_SLOT_VALUE`, so
unit-free printing costs one facts read per print.

## Python

`from verin import units`: `units.si` holds every unit by symbol
(`from verin.units.si import kg, m, s`, micro as `μ`); `units.mass`,
`units.length`, ... are kinds, each holding its units as attributes
(`units.length.km`), its set (`.set`), and its signed partner
(`.difference`). `Symbol("m", quantity=units.mass)` makes a mass
(non-negative, real); `domain=` narrows the values. Both modules are built at
import from `unit_catalogue()`, so the catalogue lives in Rust only.

## Additional SI-compatible unit systems

`units.imperial` and `units.us_customary` keep their gallons, pints and fluid
ounces separate. The international inch, foot, yard and pound are shared
standards, exposed from `units.imperial`. The US survey foot is historical
and never preferred. `units.astronomical` supplies parsec, Julian year,
light-year and jansky; `units.cgs` supplies dyne, erg, gal, poise and stokes.
Each scale is exact, including the parsec's factor of $1/\pi$. The
append-only table in `crates/units/data/systems.tsv` is compiled by Cargo's
cached build step. Qualified names work in Rust and C unit lookup and in
text, for example `Expression.parse("3 [imperial.gallon]")`.

Convert to a specific unit or to a module's preferred units. The imperial
and US modules prefer yard, pound and their respective gallons. The US
module also prefers Fahrenheit for absolute temperatures, not differences.
The astronomical module prefers parsec, Julian year and jansky; mechanical
CGS prefers its listed units. Unlisted kinds fall back to coherent SI.

## Nominal astronomical constants

`verin_units::Nominal` builds the IAU 2015 Resolution B3 nominal values as
exact coherent-SI quantities in Rust. The cached build step compiles
`crates/units/data/nominal.tsv` to data. A nominal mass parameter is $GM$,
with units of cubic metres per second squared, not a mass in kilograms.
**Approved 2026-12-19:** Python `units.nominal.solar_mass_parameter` and the
other IAU nominal quantities by full name (`*_mass_parameter` is GM, not a mass);
C a keyed `verin_nominal` query. Exact constants only for now. Measured CODATA
constants (a provisional design: a `MeasuredQuantity` type with standard
uncertainty propagated per the GUM, never exact, never an enclosure) and
decibel levels and gains (convention from the reference's dimension,
Celsius-style arithmetic) are deferred; nothing may treat measured G as exact.

## Offset scales

`units.temperature.celsius.at(20)` constructs exactly `5863/20·K`;
`units.temperature.celsius.difference(5)` constructs a signed change of 5 K.
`20·celsius`, and any other arithmetic on the offset scale itself, raises
naming both constructors. Absolute temperatures are stored in kelvin.
`(2 * celsius.at(20)).convert_units(celsius)` displays `313.15 °C`; it is a
view of the exact kelvin value, not an offset factor, and ordinary arithmetic
consumes that underlying value. Code output recreates the view with
`.convert_units(celsius)`. A temperature difference (including subtraction of
absolute temperatures) does not accept an absolute Celsius display target.

## Calculus and solving

The plug-in checks a derivative's dimension against the input dimension
quotiented by the differentiation variable's dimension to the given order.
Integration multiplies by the variable's dimension; a result the algorithms
cannot build with that dimension stays unevaluated. A logarithmic
antiderivative uses a dimensionless coherent reading (for example
`log(abs(t/s))` for a time variable). Solving checks both equation sides and
restricts candidates by the unknowns' dimensions, kinds, and declared domains;
for example, a positive-length root stays a length, and a negative mass is
not a solution for an ordinary mass symbol. The areas reach these checks
through registered properties and do not depend on the units crate.

## Not built yet

Solar mass
requires measured-constant uncertainty. Logarithmic levels and gains, the
CODATA quantity and uncertainty bridge, the electromagnetic CGS dimension
systems, and natural-unit correspondence and restoration are not built.
No new Lean proofs are part of this build.

## Speed

Paired A/B against main (5511f0c), `just bench --compare`, all 380 rows,
instructions:

- *First build* (slot hook on every new node): B/A geometric mean 1.0134; 84
  rows slower, up to 1.157× (`Add_thousands`), dense matrix add 1.06×. Not
  acceptable, hence the kernel's `HAS_SLOT_VALUE` bit.
- *With the bit*: geometric mean 0.9987, median |ln(B/A)| 0.0048 (the A/A
  floor of this machine is about 0.005); 14 rows flagged slower, all
  printing (the unit lookup per node, then gated once per print) plus
  `TimeMatrixGetItem`.
- *With the printing gate* (flagged rows rerun): every printing row the same
  except one 3% row at 3% spread; `Add_thousands` 1.0000; dense add the
  same or faster.
- `TimeMatrixGetItem` showed 1.037× in the first runs and is the same
  (1.0000 to 1.0135, two reruns) since; a probe of `entry` counts the same
  first-call and steady-state instructions on main and on the branch.
- *Against main after merging it (56c1dd9)*: geometric mean 0.9981, median
  |ln(B/A)| 0.0030; 380 rows the same, one flagged:
  `TimeExpand.time_expand_nothing_todo` (85k against 91k instructions). It
  is a layout artifact, not work: its per-process counts are bimodal (about
  85k or 91k, in both builds); the code that moves it (the sets crate's
  plug-in fallback) never runs during the workload (traced: zero calls);
  and main itself with one never-taken branch added to that function moves
  the same row the same way (91.0k and 92.0k against 85.6k and 84.8k).

No SymPy units workload is in `benchmarks/blocked.json` (its physics items
are mechanics and second quantization), so none was unblocked and there is
no speed against symrs to report yet.

### Exact catalogue follow-up

Paired `just bench --compare main --threads 1 --baselines never` against
`167450f0775f`, 445 measured workloads: B/A geometric mean 0.9996 and median
absolute log ratio 0.0023; `Add_thousands` 1.0000 and matrix entry workloads
unchanged within spread. Four GCD workloads were flagged 2.0–3.1% slower;
no printing workload was flagged slower. Seven integration workloads failed
reference checks on both builds, so the command returned nonzero and excluded
those rows from the ratios.

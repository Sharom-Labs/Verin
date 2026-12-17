# Units (as built, 2026-12-17)

The approved design is the symrs units design (approved 2026-12-11, in the
symrs repository: `docs/design/units.md`, tracker T0563): dimensions,
dimension systems, quantity kinds, units, and unit systems, with quantities as
ordinary expressions. This page records what the Cedar bones build of it, and
where Cedar's own approved designs changed how. Every name below that the
symrs design did not approve is a proposal, listed in
[open questions](open-questions.md#units-2026-12-17).

Scope ([scope](scope.md)): the units core as the first plug-in crate, never in
the kernel: dimensions with rational exponents as a build-time fact, quantity
arithmetic with dimension checks at construction, SI base and common derived
units, `quantity=` on `Symbol`, and `.convert_units` within SI.

## How it plugs in

`cedar-units` registers through `RegistryBuilder` like any area. The kernel
did not change.

- **A fact slot, `dimension`.** Every node that contains a unit or a
  `quantity=` symbol gets its dimension when it is built; every other node has
  no slot value. The slot hook raises when dimensions don't fit, so
  `kg + m` is an error at construction (errors, not warnings).
  *Why a slot and not a kernel bit:* the symrs design put a units bit into
  the kernel's child-flag pass. Cedar's architecture keeps units out of the
  kernel and gives plug-ins registered fact slots for exactly this, so the
  slot is the Cedar-consistent option (recorded as a conflict). Its cost for
  unit-free work is one empty-list check per argument of each new node (see
  "Speed").
- **Unit atoms are calls `Unit(code)`** of a function the crate registers: a
  positive real constant (so `sqrt(m²) = m` and `0·kg = 0` by the ordinary
  rules), marked total, whose facts rule writes its dimension into the slot.
  The code is the catalogue position times 32 plus the prefix slot; the
  catalogue is append-only, so codes are stable in saved work. The head is
  capitalized like the set heads, so a variable called `unit` in parsed text
  stays a variable.
- **Kinds are sets.** `Quantities(kind, values)` is the set of quantities of a
  kind whose value in coherent SI units lies in `values`. A `quantity=` symbol
  is a symbol whose domain is that set, which is Cedar's (and Lean's) reading
  of a symbol: a variable plus a membership hypothesis, `m ∈ masses`. So
  `quantity=` needed no new symbol field, one name keeps one kind (another
  kind is a `NameConflict`, as another domain is), and the C API makes
  quantity symbols with `cedar_symbol` and a domain. `Quantities(kind)` takes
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
| sum, piecewise values | every term has one dimension; a unit-free term is dimensionless (so `x·m + x` raises: a symbol without `quantity=` is a plain number, as approved) |
| product | dimensions multiply |
| power | a base with a dimension takes only a rational exponent (`m^(3/2)` is fine, `m^n` raises); exponents are dimensionless |
| `=`, `≠`, `<`, `≤`, `>`, `≥` | both sides have one dimension; the integer 0 fits any (`m > 0`) |
| `abs`, `conjugate`, `real_part`, `imaginary_part`, `hold` | keep their argument's dimension |
| `∈`, logic, quantifiers, tuples | carry no dimension |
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
dimensions, between angles and plain numbers, between groups that share a
dimension, and for measured scales. A `quantity=` symbol converts by its kind:
a mass `m` in grams is `1000·m/kg·g`.

**Certification.** `convert_units` declares the claim `equivalence` and the
certificate kind `unit_conversion`. Its checker reads both sides as exact
monomials (a rational coefficient times atoms to rational powers, every unit
expanded from the catalogue with its prefix as a power of ten) without
building any expression, and compares them exactly: `CedarProved`, or
`Failed` for a wrong coefficient. Sums are reported `Unsupported`. The kind
is registered by `checking`; the checker lives in `cedar-units`, which owns
the scales (recorded as a question).

## Offset scales

`temperature_at(celsius, 20)` is `5863/20·K`, `temperature_difference(celsius,
5)` is `5·K` (Rust API; the approved Python spelling is
`units.temperature.celsius.at(20)` and `.difference(5)`, not wired yet).
`20·celsius`, and any other arithmetic on the offset scale, raises naming
both. Temperatures are stored in kelvin, as approved.

## Not built yet

- `.convert_units(units.si)` and other module targets; the kind-preserving
  coherent choices for `units.si`.
- Converting to `celsius` for display; the difference kind for temperatures
  (a difference is a plain kelvin value for now).
- Kinds that share a dimension beyond the conversion groups (torque and
  energy, `.as_kind`), logarithmic units, and everything in stages 3 to 6 of
  the approved design (imperial, US customary, astronomical, constants, CGS,
  natural units).
- Dimension checks inside `derivative`, `integrate`, and `solve` beyond what
  construction already enforces.

## Speed

Unit-free construction pays the slot hook on each new node: a function call
and one check per argument that its slot list is empty. Paired A/B against
main on the real workloads: see the hand-in measurements below (filled in
when measured).

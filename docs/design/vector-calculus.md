# Vectors, points and vector calculus

Vectors represent displacements; points represent positions. Neither is a
row or column matrix. A frame gives components, not the identity of a
vector or a point. Operations that need no choice of basis are methods.

## First slice: the standard frame

- `Frame.world` is the root. `Vector(1, 2, 3)` and `Point(1, 2, 3)` use
  it, and accept the explicit `frame=Frame.world` spelling.
- `u.components()` and `p.coordinates()` read the standard-frame
  components; the optional explicit frame is the same root in this slice.
  `u.dimension` gives the dimension; `u[i]` reads a single component
  using a zero-based index in the standard frame.
- `u.dot(v)` is bilinear, without conjugation. `u.cross(v)` is the
  right-handed 3D cross product and raises in other dimensions.
  `u.norm()` is Euclidean, using absolute values squared for complex
  components. A finite `p=` must be real and at least one; `p=infinity`
  takes the maximum component magnitude.
- Vector addition, subtraction, scaling and division preserve vectors.
  Point minus point is a vector; translating a point by a vector is a
  point. A sum of points, a scalar multiple of a point, or a binary
  operation on incompatible dimensions is an argument error, not a
  different operation chosen by the engine.

`Vector`, `Point`, and `Frame` are expression values. Construction and
arithmetic use the same scalar engine rules (including argument domains
and definedness). An operation neither assumes an undecided condition nor
drops a condition from its inputs. A well-formed mathematical operation
that cannot yet be evaluated remains an incomplete value; an invalid
argument is an error. No result gets an independent proof claim merely
because its coordinates were computed exactly.

The shared declarations give the Rust, C and Python interfaces. Python
uses the approved positional component syntax; Rust and C pass the same
ordered component data as a slice. The root is a class value in Python and
a nullary operation in the handle-based Rust and C APIs. No second
arithmetic implementation lives in a binding.

## Standard-frame symbols

`Symbol("u", domain=Reals**3)` is a vector symbol and
`Symbol("p", domain=EuclideanSpace(3))` is a point symbol. Both keep the
`Symbol` class. The domain, not the symbol name, determines which affine
operations are valid. `Symbol("n", domain=UnitVectors(3))` is a real
vector and supplies the exact identities `n.dot(n) == Integer(1)` and
`n.norm() == Integer(1)`.

Components project from the whole value: substituting `Vector(2, 5, 9)`
for `u` in `u[1]` gives `Integer(5)`. `str(u[1])` uses square brackets,
while pretty and LaTeX output use a subscript. The `dimension` property returns an exact expression. For symbolic dimensions,
a projection carries its index bound when the bound cannot be proved;
enumerating a component list requires a known size.

## Products, angles and interpolation in the standard frame

- `u.inner(v)` conjugates the first vector; `u.dot(v)` does not.
  `u.outer(v)` returns the matrix with rows given by the components of
  `u` times `v`. `u.normalize()` divides by the Euclidean norm and has a
  hole at the zero vector. `Vector.filled(value, dimension, frame=...)`
  repeats a component in the given frame, defaulting to `Frame.world`.
- `u.angle_to(v)` is the unsigned angle between nonzero real vectors.
  A signed angle uses the counterclockwise orientation in 2D; in 3D
  it requires `axis=` to determine the orientation. For points, use
  `a.angle_to(b, at=o)` to give the vertex.
- `p.distance(q)` measures Euclidean distance and `p.midpoint(q)` returns
  a point. `a.lerp(b, t)` also works for vectors and permits extrapolation.
- `a.apply_each(f, with_index=True)` passes the component and its zero-based
  index to an expression function. The default passes the component alone.
  The output keeps the input kind, and components are taken in the given
  `frame=` (default `Frame.world`).

## Scope and representation

The initial cross product computes the three oriented minors directly.
It does not expose a bivector or a dual operation; those require the
separate geometric-algebra layer. Only standard-frame components are
accepted here. This slice does not define transformation rules for axial
vectors.

## Differential operators in the standard frame

With no owning chart, give the independent variables in their basis order:
`f.gradient((x, y, z))`, `F.divergence((x, y, z))`, `F.curl((x, y, z))`,
and `f.laplacian((x, y, z))`. Other symbols remain parameters. The
argument must be explicit in this slice; a variable list is not guessed
from the field's free symbols. Axis order determines orientation.

The gradient is a covector. Pair it with a unit direction `u` using
`f.gradient((x, y, z)).dot(u)` to differentiate along that direction.
A two-dimensional curl is a scalar; in three dimensions it is a vector.
The standard-frame vector Laplacian differentiates each component twice
along each axis and sums. These operations keep the original field's
conditions and any conditions introduced by differentiation, including
when the value simplifies to zero.

## Frames and rotations

A child `Frame` has an immutable parent and a pose mapping its coordinates
into that parent. A `Rotation` turns vectors and points about the origin;
a `RigidTransform` also translates points but never vectors. Transforms
apply on the left: `B * A * v` applies `A`, then `B`. A matrix supplied as a
rotation must be orthogonal with determinant one; reflection is not rotation.

Construction in a child frame stores the value in world coordinates, so
different frame descriptions of the same point or vector compare equal.
`p.coordinates(frame)` and `v.components(frame)` express it in the requested
frame without changing the value. Symbolic placements use the scalar engine's
conditions rather than assuming an unproved rotation.

### Inspecting and composing transforms

A rotation exposes its principal angle in two and three dimensions. In three
dimensions it also gives a unit axis, a scalar-first unit quaternion with
nonnegative scalar part, or Euler angles for a declared axis sequence and
axes convention. At gimbal lock the last fixed-axis angle (first moving-axis
angle) is zero; the other angles still reproduce the rotation. The identity
has no unique axis. Spherical interpolation uses the shorter path and does
not choose a path at exactly opposite orientations or unit directions.

An affine map with linear part $M$ maps points by $Mp+t$, vectors by $Mv$,
and covectors by $M^{-T}n$. `to_homogeneous_matrix()` returns the block matrix
with rows `[M | t]` and a final row `[0 | 1]`. `Reflection(n)` is the mirror
through the origin normal to `n`. Two such mirrors in 3D compose to a rotation.
`Scaling` uses real nonzero factors, optionally about a fixed point. A
symbolic factor retains its nonzero condition. An all-unit scaling is an
identity rotation.

Use `T * [Point(1, 2, 3), Vector(1, 0, 0)]` to apply a transform to mixed
geometric values at once. Lists, tuples and sets are returned in the same
container type. Only points get the translation. Ordinary Python iterables can
use `map(T, items)`, and numbers are not interpreted as point coordinates.
Bulk application reads the linear part once and prepares the inverse transpose
only when it encounters a covector.

`Frame.tree(camera, lidar)` walks the frames present in its arguments and
returns nested `(frame, children)` expressions. It does not enumerate frames
that merely exist in the workspace.

## Owned coordinates

Use `X = Coordinates.cartesian("x", "y")`, then `x, y = X` to introduce a chart.
`(x**2 + y**2).gradient()` infers `X`; a plain parameter is not a chart
coordinate and is held fixed. Pass an explicit tuple of variables to keep
plain Cartesian partial derivatives. A chart argument chooses the axes and
orthonormal basis; `Vector(X, (f, g)).in_coordinates(S)` also changes the
components and translates the argument of the field between frame origins.

`Coordinates.polar(radius="r", azimuth="phi")`,
`Coordinates.cylindrical(radius="r", azimuth="phi")` and
`Coordinates.spherical(radius="r", polar="theta", azimuth="phi")` use
nonnegative radius, polar angle from positive z, and azimuth from positive x
toward positive y. Cylindrical charts use `z` for their axial coordinate.
Cartesian axes have unit scale factors and use the direct partial-derivative
path. The orthogonal scale factors are `(1, r)` in polar coordinates,
`(1, r, 1)` in cylindrical coordinates, and `(1, r, r sin(theta))` in spherical
coordinates. Metric operations retain the singular origin, axes, and angular
seam as exclusions. Hessians are in the orthonormal basis; they include the
change of basis, not just second partials. When the mixed coordinate
partials agree, only one triangle is stored, with both triangles available
through the matrix interface. If that agreement is not established, no
entry is replaced by its transpose. A fixed-size vector symbol may supply
Cartesian differentiation variables. `F.jacobian()` instead differentiates
the listed components with respect to the chart axes.

A child frame supports three-dimensional charts. Planar charts use the world
frame. Use `Vector(X, components)` to identify the basis of a field in a
curvilinear chart or child frame. An ordinary world-frame vector is not
silently reinterpreted as components in a different basis.

`F.potential()` returns an exact primitive with a fresh additive constant
when its gradient can be verified on the field's domain. In an orthonormal
curvilinear basis it integrates the covector with components `h_i F_i`,
where `h_i` is the metric scale factor. The result retains the chart's
singular set and all holes of the field, including conditions on a
restricted field supplied with `.assume(...)`.

`F.is_conservative()` returns `Unknown` when neither a verified primitive
nor a witness of nonconservativity is found. Zero curl alone is not a
certificate on a domain with holes. For example, `(-y, x)/(x² + y²)` has
no global potential on the punctured plane; restricting it to `x > 0`
admits an arctangent primitive guarded by that restriction.

## Oriented integrals (next slice)

Start with `C = Curve.parametric(t, (x_t, y_t), over=(a, b))` and
`F.line_integral(along=C)`. The tuple gives the curve's Cartesian components
in the world frame. The curve binds `t` in its components and traverses the
interval in increasing parameter order. `C.reversed()` reverses traversal
of the same path. The field's spatial axes and the curve's bound parameter
have different roles, even if they have the same printed name.

For a field in an owned Cartesian chart, express the field in the curve's
frame and substitute the curve for the spatial axes simultaneously. Leave
other symbols as parameters. An ordinary vector with no chart does not
specify a map from free symbols to spatial axes; do not choose that map by
sorting their names. For the first cut, use chart-owned fields or constant
vectors rather than guessing a basis or variable order.

Integrate the dot product of the pulled-back field and the curve velocity
using the existing definite integrator. Pull back the field's conditions as
well as its components. A zero factor in the dot product must not remove a
condition from the path. Prove existence before returning an exact value:
keep an unevaluated integral when existence or evaluation is undecided, and
report nonexistence only when proved.

The direction and measure are separate. Reversal negates the tangential
integral, while `f.integrate((x, y), over=C)` integrates against arc length
and is unchanged on reversal. The tuple binds the ambient Cartesian axes
in component order; other field variables remain parameters. The curve
parameter is bound independently. A chart-owned tuple uses its frame to
interpret the field. A stationary point has zero speed but cannot erase a
hole in the field or curve. Numeric quadrature observes the same path
conditions as symbolic evaluation.

A componentwise vector integral can follow the tangential slice. Surface
flux needs an oriented surface parameterization:
`F.flux(through=S)` pairs the field with the ordered area normal, not a unit
normal alone. Do not infer outward orientation for a generic surface patch;
`region.boundary` supplies positive orientation for a boundary. Curvilinear
pullbacks, geometry shapes beyond the required curve and surface,
geometric algebra, tensors and mechanics are not part of the first cut.

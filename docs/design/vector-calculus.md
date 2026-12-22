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

## Scope and representation

The initial cross product computes the three oriented minors directly.
It does not expose a bivector or a dual operation; those require the
separate geometric-algebra layer. Only explicit finite scalar components
and the standard frame are accepted here. This slice does not give shape
semantics to symbols or define transformation rules for axial vectors.

## Later slices

1. Add frames with parent and pose; convert only when components are
   requested. A pose maps child coordinates to parent coordinates,
   translating points but not vectors.
2. Add `Coordinates` and chart-owned coordinates. A Cartesian fast path
   avoids metric overhead; cylindrical and spherical charts derive
   `gradient`, `divergence`, `curl` and `laplacian` from the chart. Infer
   the chart only when there is a single owner; other symbols remain
   parameters.
3. Add oriented `line_integral` and `flux`. Keep explicit domain holes
   and distinguish an unevaluated integral from nonexistence.

Geometry shapes, geometric algebra, tensors and mechanics are outside
this work. Coordinate conventions, field constructors, and orientation
follow the approved design when their slices are implemented; they are
not alternate entry points in the first slice.

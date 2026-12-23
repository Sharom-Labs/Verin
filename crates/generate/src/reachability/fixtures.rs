//! Small, valid operands shared by the generated calls in all three bindings.
//! Most come from the declared argument shape; semantic refinements (e.g. a
//! polynomial's generator or a scoped ring element) are supplied here.

use verin_declarations::{Operation, Parameter, Type};

use Input::{Expr as E, Integer as I, List as L, Text as T};

#[derive(Clone, Copy)]
pub(super) enum Input {
    Expr(&'static str),
    Integer(i64),
    Bool(bool),
    Text(&'static str),
    List(&'static [Input]),
    Ring,
    RingElement,
}

const MATRIX: Input = E("matrix((2,0),(0,3))");
const X: Input = E("x");
const XS: Input = L(&[X]);
const COND: Input = E("x = 1");
const POLYNOMIAL: Input = E("x^2 - 1");
const SOLUTION: Input = E("solution((x = 1,), (x,), FiniteSet(1))");
const SERIES: Input = E("truncated_series(x, 0, 0, 0, 3, 0, 1, 1, 1/2)");
const INTERVAL: Input = E("Interval(1, 2, false, false)");
const RECTANGLE: Input = E("ComplexInterval(Interval(1,2,false,false), Interval(3,4,false,false))");
const RULE: Input = E("rule((t ↦ (pattern_variable(t, Complexes, (), ()), 2, true)))");

pub(super) fn argument(op: &Operation, p: &Parameter) -> Input {
    match (op.name, p.name) {
        ("chinese_remainder", "residues") => L(&[I(2), I(3)]),
        ("chinese_remainder", "moduli") => L(&[I(3), I(5)]),
        (_, "n") if op.area == verin_declarations::Area::NumberTheory => E("360"),

        ("polynomial_ring.apply", "ring") => Input::Ring,
        ("ring" | "polynomial_ring.evaluate", "expression") => Input::RingElement,
        ("polynomial_ring", "coefficient_domain") => E("Rationals"),
        ("degree" | "reduce" | "is_in_ideal", "expression") => POLYNOMIAL,
        (
            "gcd" | "pseudo_remainder" | "subresultants" | "resultant" | "discriminant",
            "expression",
        ) => POLYNOMIAL,
        ("gcd" | "pseudo_remainder" | "subresultants" | "resultant", "other") => E("x - 1"),
        ("root_of", "index") => I(0),
        ("to_root" | "minimal_polynomial", "expression") => E("sqrt(2)"),
        ("sum" | "product", "expression" | "variables") => X,
        ("sum" | "product", "over") => E("(1, 3)"),
        (_, "answer") if p.kind == Type::NoLimit => {
            E("no_limit(1/x, x, 0, one_sided_limits(-infinity, infinity))")
        }
        (_, "series") => SERIES,
        ("coefficient_of", "power") => E("x^2"),
        ("limit" | "series_expansion" | "derivative" | "integrate", "expression") => E("x^2"),
        ("element_of", "set") => E("Reals"),
        ("arcosh", _) => E("2"),
        ("phase", _) => E("I"),
        ("unit_vectors" | "euclidean_space", "dimension") => E("3"),
        ("contains", "vector") => E("Vector(0)"),
        ("matrix_add" | "matrix_multiply", "other") => MATRIX,
        ("linear_solve" | "decomposition.solve", "right_side") => E("matrix((4,), (9,))"),
        ("complex_interval", _) => INTERVAL,
        ("complex_interval_real" | "complex_interval_imaginary", _) => RECTANGLE,
        ("parse", _) => T("x + 1"),
        ("rule", "pattern") => X,
        ("as_equation", _) => RULE,
        ("replace_matching", "pattern") => L(&[RULE]),
        ("replace_matching", "expression") => X,
        ("substitute" | "substitute_exact", "expression") => E("x + 1"),
        ("substitute" | "substitute_exact", "replacements") => L(&[L(&[X, E("2")])]),
        ("image_set", "element") => E("(x, 1/x)"),
        ("image_set", "parameters") => L(&[X]),
        ("finite_set", "members") => L(&[E("1"), E("2")]),
        ("interval", "end") => E("2"),
        ("operator.from_formula", _) => E("(f ↦ f)"),
        ("operator.apply", "f") => E("sin"),
        ("solve", "expression") => COND,
        ("explicit", _) | ("when", "expression") => SOLUTION,
        ("curl" | "divergence", "expression") => E("Vector(y, 0, x)"),
        ("gradient" | "hessian" | "laplacian", "expression") => E("x^2 + y^2"),
        ("jacobian", "matrix") => E("Vector(x, x^2)"),
        ("jacobian", "variables") => L(&[X]),
        ("convert_units" | "as_kind", "expression") => E("1[m]"),
        ("unit", _) => T("m"),
        ("quantity_kind", _) => T("length"),
        (name, _) if name.starts_with("solution_") => SOLUTION,
        ("vector" | "point", "components") => L(&[E("1"), E("2"), E("3")]),
        ("rotation.euler", "sequence") | ("rotation.to_euler", "seq") => T("zyx"),
        ("rotation.axis" | "rotation.to_axis_angle", "rotation") => {
            E("rotation_quaternion(1,0,0,1)")
        }
        ("vector.slerp", "vector") => E("Vector(1,0,0)"),
        ("vector.slerp", "other") => E("Vector(0,1,0)"),
        ("transform_apply_collection", "values") => L(&[E("Point(1, 2, 3)"), E("Vector(4, 5, 6)")]),
        ("frame.tree", "things") => L(&[E("frame_world")]),
        ("scaling", "factors") => E("2"),
        ("rotation.euler", "angles") => L(&[E("0"), E("0"), E("0")]),
        ("curve.parametric", "components") => L(&[X, E("0"), E("0")]),
        ("curve.parametric", "over") => L(&[E("0"), E("1")]),
        ("curve.parametric", "parameter") => X,
        ("coordinate_jacobian", "matrix") => E("matrix((x,), (x^2,))"),
        ("coordinate_jacobian", "variables") => L(&[E("x")]),
        ("coordinate_vector", "components") => L(&[E("1"), E("2")]),
        ("coordinates.cartesian", "names") => L(&[T("reach_chart_x"), T("reach_chart_y")]),
        ("coordinates.polar" | "coordinates.cylindrical" | "coordinates.spherical", "radius") => {
            T("reach_r")
        }
        ("coordinates.spherical", "polar") => T("reach_theta"),
        ("coordinates.polar" | "coordinates.cylindrical" | "coordinates.spherical", "azimuth") => {
            T("reach_phi")
        }
        ("vector.in_coordinates" | "vector.is_conservative" | "vector.potential", "vector") => {
            E("coordinate_vector(coordinates_cartesian(((120,), (121,)), frame_world), (1, 2))")
        }
        ("vector.in_coordinates", "coordinates") => {
            E("coordinates_cartesian(((97,), (98,)), frame_world)")
        }
        ("rotation.matrix", "matrix") => E("matrix((0,-1),(1,0))"),
        ("rotation_apply" | "rigid_transform_apply" | "affine_transform_apply", "value") => {
            E("Point(1, 2, 3)")
        }
        ("affine_transform", "linear") => E("matrix((2,0,0),(0,1,0),(0,0,1))"),
        (_, "matrix") => MATRIX,
        ("associated_legendre" | "spherical_harmonic", "order") | (_, "degree")
            if op.area == verin_declarations::Area::SpecialFunctions
                && p.kind == Type::Expression =>
        {
            E("1")
        }
        ("hypergeometric", "upper" | "lower") => L(&[E("1")]),
        ("appell_f1", "upper_per_variable") => L(&[E("1"), E("2")]),
        (_, "polynomial") => E("x^2 - 2"),
        (_, "polynomials") => L(&[E("x - 1")]),
        (_, "variable") => X,
        (_, "variables" | "unknowns") if p.kind == Type::List(&Type::Expression) => XS,
        ("decomposition.factor", "factor") => T("V"),
        _ => match p.kind {
            Type::Integer => I(1 + i64::from(op.name == "finite_field")),
            Type::Bool => Input::Bool(true),
            Type::Text => T("reachability_argument"),
            Type::Choice(choices) => T(choices[0]),
            Type::DecimalLiteral => T("0.125"),
            Type::RingNames => T("reachability_ring_x"),
            Type::Expression | Type::FloatInput | Type::RingValues => E("1/2"),
            Type::Condition => COND,
            Type::SetExpression => E("FiniteSet(1, 2)"),
            Type::SeriesExpansion => SERIES,
            Type::MathSequence => E("math_sequence((1, 2))"),
            Type::Subspace => E("subspace((), matrix((1,),))"),
            Type::RowReduction => E("row_reduction(matrix((1,),), (0,))"),
            Type::Eigenspace => E("eigenspace(2, 1, (matrix((1,), (0,)),), matrix((2,0),(0,3)))"),
            Type::EigenDecomposition => {
                E("eigen_decomposition(matrix((1,0),(0,1)), matrix((2,0),(0,3)))")
            }
            Type::MatrixDecomposition => {
                E("eigen_decomposition(matrix((1,0),(0,1)), matrix((2,0),(0,3)))")
            }
            Type::JordanDecomposition => {
                E("jordan_decomposition(matrix((1,0),(0,1)), matrix((2,0),(0,3)))")
            }
            Type::Matrix | Type::MatrixInput => MATRIX,
            Type::Vector => E("Vector(1, 2, 3)"),
            Type::Point => E("Point(1, 2, 3)"),
            Type::Curve => E("parametric_curve((t ↦ (t, 0, 0)), 0, 1, false)"),
            Type::Coordinates => E("coordinates_cartesian(((120,), (121,)), frame_world)"),
            Type::Frame => E(
                "frame_child(reachability_frame, frame_world, rigid_transform(rotation_identity(3), Vector(1, 0, 0)))",
            ),
            Type::Rotation => E("rotation_identity(3)"),
            Type::RigidTransform => E("rigid_transform(rotation_identity(3), Vector(1, 0, 0))"),
            Type::AffineTransform => {
                E("affine_transform(matrix((2,0,0),(0,1,0),(0,0,1)), Vector(1,0,0))")
            }
            Type::Float => E("Float(1/8,bits=53)"),
            Type::Approximation => E("numeric(1/3,bits=53)"),
            Type::Operator => E("Operator((f ↦ f))"),
            Type::Function => E("(#1 ↦ #1)"),
            Type::OffsetScale => E("[celsius]"),
            Type::UnitTarget => E("[cm]"),
            Type::QuantityKind => E("Quantities(0, Reals)"),
            _ => panic!(
                "no reachability fixture for {}.{} ({:?})",
                op.name, p.name, p.kind
            ),
        },
    }
}

// Operations that need a non-default option for a valid, bounded example.
pub(super) fn option(op: &Operation) -> Option<(&'static str, Input)> {
    match op.name {
        "coordinate_jacobian" => Some(("variables", XS)),
        "curl" | "divergence" | "gradient" | "hessian" | "laplacian" => {
            Some(("variables", L(&[X, E("y"), E("z")])))
        }
        "point.angle_to" => Some(("at", E("Point(0, 0, 0)"))),
        "series_expansion" => Some(("up_to", E("3"))),
        "image_set" => Some(("where", E("x != 0"))),
        "limit" => Some(("to", E("0"))),
        name if name.starts_with("elliptic_integral_") => Some(("parameter", E("1/4"))),
        "jacobi_sn" | "jacobi_cn" | "jacobi_dn" | "jacobi_amplitude" => {
            Some(("parameter", E("1/4")))
        }
        _ => None,
    }
}

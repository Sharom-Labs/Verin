//! No operation may return a result that is defined where its input isn't.
//!
//! The test takes every declared operation from the registry, builds
//! arguments from its signature, and puts a value that doesn't exist at
//! `y = 0` into one of them. The result must then not exist at `y = 0`
//! either. A new operation is covered without a change here. If it can't be
//! (its answer can't carry a condition, or it takes objects this test
//! doesn't build), it has to be listed below with the reason. An entry that
//! isn't needed fails the test too.

use std::collections::{BTreeMap, BTreeSet};
use std::time::Duration;

use verin::*;

use crate::support::*;

/// Results that are defined at `y = 0` on purpose.
const DEFINED_MORE_WIDELY: &[(&str, &str)] = &[
    (
        "column",
        "whether an entry keeps the other entries' conditions is an open choice",
    ),
    ("entry", "as `column`"),
    ("row", "as `column`"),
    ("free_symbols", "lists the symbols of the written form"),
    ("shape", "counts the rows and columns of the written form"),
    ("vector.dimension", "counts the written components"),
    (
        "replace_matching",
        "a replacement that is never used isn't evaluated",
    ),
    (
        "substitute",
        "the value for a symbol that doesn't occur isn't evaluated",
    ),
    ("substitute_exact", "as `substitute`"),
    ("frame.tree", "lists the frames among the values given"),
    (
        "matrix_condition",
        "reads the stated condition, not where the answer shows more",
    ),
    (
        "solution_general",
        "`solution_definedness` says where the equations are defined",
    ),
    ("solution_set", "as `solution_general`"),
    ("solution_unknowns", "lists symbols"),
    ("solution_values", "as `solution_general`"),
    ("up_to", "the order that was asked for"),
    (
        "vector.filled",
        "no component takes the value if there are none",
    ),
];

/// Operations that answer with a truth value or a number outside the
/// expressions, which has no place for a condition.
const BARE_ANSWERS: &[(&str, &str)] = &[
    (
        "allows",
        "asks about the points where both sides have a value",
    ),
    ("always", "as `allows`"),
    ("sometimes", "as `allows`"),
    ("degree", "a property of the polynomial as written"),
    ("is_complete", "a property of the written form"),
    ("is_diagonalizable", "a truth value"),
    ("is_in_ideal", "a truth value"),
    ("is_invertible", "a truth value"),
    ("is_zero_dimensional", "a truth value"),
    ("operation_count", "counts the written form"),
    (
        "pivot_columns",
        "a list of numbers; see docs/design/pivot-columns-conditions-proposal.md",
    ),
    ("row_reduction.pivot_columns", "as `pivot_columns`"),
    ("sequence.len", "counts the items"),
    ("solution_is_finite", "a truth value"),
];

/// Operations for which the arguments below give no result that can be
/// compared. A name that ends in `.` stands for every method with that
/// prefix.
const NOT_REACHED: &[(&str, &str)] = &[
    ("all_roots", "takes rational coefficients"),
    ("as_equation", "takes a rule"),
    ("as_kind", "takes a quantity"),
    ("complex_interval", "takes intervals of numbers"),
    ("complex_interval_imaginary", "takes a complex interval"),
    ("complex_interval_real", "takes a complex interval"),
    ("convert_units", "takes a unit"),
    ("coordinate_jacobian", "takes coordinates"),
    ("coordinate_vector", "takes coordinates"),
    ("coordinates.", "the optional frame is no scalar"),
    ("coordinates_unpack", "takes coordinates"),
    ("curve.", "takes coordinates"),
    ("decomposition.kind_of", "answers with a name"),
    ("describe", "answers with text, which shows the guards"),
    ("divisor_sum", "takes an integer"),
    ("enclosure", "takes an approximation"),
    ("euclidean_space", "takes a dimension"),
    ("euler_totient", "takes an integer"),
    ("exact", "takes a literal"),
    ("float", "takes a literal"),
    ("float_bits", "takes a float"),
    ("frame", "takes a pose"),
    ("frame.ancestors", "lists frames"),
    ("general_term", "takes a series"),
    ("incomplete_parts", "a complete input has none"),
    ("is_prime", "takes an integer"),
    ("next_prime", "takes an integer"),
    ("no_limit.bounds", "the same code as `no_limit.left`"),
    ("numeric", "refuses an input with symbols"),
    ("operator.", "takes an operator"),
    ("point.apply_each", "takes a function"),
    ("polynomial_ring", "takes a coefficient domain"),
    ("polynomial_ring.", "takes a ring element"),
    ("prime_factors", "takes an integer"),
    ("real_roots", "takes rational coefficients"),
    ("ring", "takes a ring element"),
    ("root_of", "takes rational coefficients"),
    ("solution_definedness", "answers with the condition itself"),
    (
        "solution_free_unknowns",
        "lists symbols; the example has none",
    ),
    (
        "solution_introduced_symbols",
        "lists symbols; the example has none",
    ),
    ("temperature_at", "takes a scale"),
    ("temperature_difference", "takes a scale"),
    ("to_python", "answers with text, which shows the guards"),
    ("to_root", "takes a constant"),
    ("to_text", "answers with text, which shows the guards"),
    ("unit_vectors", "takes coordinates"),
    ("vector.apply_each", "takes a function"),
    ("vector.in_coordinates", "takes coordinates"),
    ("vector.is_conservative", "answers unknown for these fields"),
    ("vector.line_integral", "takes a curve"),
    ("vector.potential", "finds none for these fields"),
];

/// Objects that don't exist at `y = 0`, for the calls below: a name, an
/// operation, and its arguments as [`written`] reads them. A list of answers
/// stands for its first one.
const OBJECTS: &[(&str, &str, &[&str])] = &[
    (
        "@series",
        "series_expansion",
        &["x^3/y + x^9", "x", "0", "5", "'both"],
    ),
    (
        "@short",
        "series_expansion",
        &["1 + x^9/y", "x", "0", "5", "'both"],
    ),
    (
        "@solution",
        "solve",
        &["x/y - 1/y", "[x]", "-", "-", "-", "-", "-", "-", "-"],
    ),
    (
        "@row_reduction",
        "row_reduce",
        &["matrix((1/y, 0), (0, 0))"],
    ),
    ("@row_reduced", "matrix_generic", &["@row_reduction"]),
    ("@null_space", "null_space", &["matrix((0, 1/y), (0, 0))"]),
    ("@row_space", "row_space", &["matrix((0, 1/y), (0, 0))"]),
    (
        "@column_space",
        "column_space",
        &["matrix((0, 1/y), (0, 0))"],
    ),
    (
        "@eigenvalues",
        "eigenvalues",
        &["matrix((abs(1/y),),)", "-", "-", "-", "-", "-"],
    ),
    (
        "@eigenspaces",
        "eigenvectors",
        &["matrix((0, 1/y), (0, 0))"],
    ),
    ("@eigenspace", "sequence.prefix", &["@eigenspaces", "#1"]),
    (
        "@all_eigen",
        "decomposition",
        &["matrix((1/y, 0), (0, 1/y))", "'eigen", "-", "-", "-", "-"],
    ),
    (
        "@all_jordan",
        "decomposition",
        &["matrix((1, 1/y), (0, 2))", "'jordan", "-", "-", "-", "-"],
    ),
    (
        "@lu",
        "decomposition",
        &["matrix((1/y,),)", "'lu", "-", "-", "-", "-"],
    ),
    (
        "@all_qr",
        "decomposition",
        &["matrix((1, 1/y), (0, 2))", "'qr", "-", "-", "-", "-"],
    ),
    ("@lu_case", "matrix_generic", &["@lu"]),
    ("@eigen", "matrix_generic", &["@all_eigen"]),
    ("@jordan", "matrix_generic", &["@all_jordan"]),
    ("@qr", "matrix_generic", &["@all_qr"]),
    ("@point", "point", &["[1/y; 0]", "-"]),
    ("@origin", "point", &["[0; 0]", "-"]),
    (
        "@rotation",
        "rotation.axis_angle",
        &["Vector(0, 0, 1/y)", "1"],
    ),
    ("@still", "rotation.axis_angle", &["Vector(0, 0, 1)", "0/y"]),
    (
        "@rigid",
        "rigid_transform",
        &["@rotation", "Vector(0, 0, 0)"],
    ),
    (
        "@moved",
        "rigid_transform",
        &["@still", "Vector(1, 0, 1/y)"],
    ),
    (
        "@affine",
        "affine_transform",
        &["matrix((1/y, 0), (0, 1))", "Vector(0, 0)"],
    ),
    ("@frame", "frame", &["'A", "-", "@moved"]),
    ("@no_limit", "limit", &["1/r + 1/y", "r", "0", "'both"]),
];

/// Calls that the signatures don't lead to, with a value or an object that
/// doesn't exist at `y = 0`.
const WRITTEN: &[(&str, &[&str])] = &[
    ("sum", &["k/y", "k", "(1, 3)"]),
    ("sum", &["2", "k", "(1, 1/y)"]),
    ("product", &["1/y", "k", "(1, 3)"]),
    ("limit", &["log(y)/x", "x", "infinity", "'both"]),
    ("gradient", &["x/y + z", "[x; z]"]),
    ("gradient", &["x + 1/y", "[x; z]"]),
    ("hessian", &["x^2 + z/y", "[x; z]"]),
    ("laplacian", &["x^2 + z/y", "[x; z]"]),
    ("divergence", &["Vector(x + 1/y, z)", "[x; z]"]),
    ("curl", &["Vector(1/y, 0, 0)", "[x; z; t]"]),
    ("jacobian", &["Vector(x + 1/y, z)", "[x; z]"]),
    ("union", &["FiniteSet(0, 1/y)", "FiniteSet(0)"]),
    ("intersection", &["FiniteSet(0, 1/y)", "FiniteSet(0)"]),
    ("difference", &["FiniteSet(0, 1/y)", "FiniteSet(0)"]),
    ("appell_f1", &["0", "1", "1", "[1/y; 1]", "1"]),
    ("vector.cross", &["Vector(1/y, 0, 0)", "Vector(1, 0, 0)"]),
    ("vector.slerp", &["Vector(1, 0)", "Vector(1, 0)", "1/y"]),
    ("point.coordinates", &["@point", "-"]),
    ("point.distance", &["@point", "@point"]),
    ("point.midpoint", &["@point", "@origin"]),
    ("point.lerp", &["@point", "@origin", "1"]),
    ("series_expansion", &["1 + x^9/y", "x", "0", "5", "'both"]),
    ("without_big_o", &["@short"]),
    ("big_o", &["@short"]),
    ("up_to", &["@short"]),
    ("coefficient_of", &["@short", "x"]),
    ("coefficient_of", &["@series", "1"]),
    ("series_add", &["@short", "@short"]),
    ("series_multiply", &["@short", "@series"]),
    ("explicit", &["@solution"]),
    ("when", &["@solution", "x > 0"]),
    ("solution_cases", &["@solution"]),
    ("solution_definedness", &["@solution"]),
    ("solution_free_unknowns", &["@solution"]),
    ("solution_general", &["@solution"]),
    ("solution_introduced_symbols", &["@solution"]),
    ("solution_is_finite", &["@solution"]),
    ("solution_set", &["@solution"]),
    ("solution_unknowns", &["@solution"]),
    ("solution_values", &["@solution"]),
    ("matrix_cases", &["@row_reduction"]),
    ("matrix_cases", &["@lu"]),
    ("matrix_generic", &["@row_reduction"]),
    ("matrix_generic", &["@null_space"]),
    ("matrix_generic", &["@row_space"]),
    ("matrix_generic", &["@column_space"]),
    ("matrix_generic", &["@all_qr"]),
    ("sequence.prefix", &["@eigenspaces", "#1"]),
    ("matrix_condition", &["@row_reduced"]),
    ("row_reduction.matrix", &["@row_reduced"]),
    ("row_reduction.pivot_columns", &["@row_reduced"]),
    ("sequence.prefix", &["@eigenvalues", "#1"]),
    ("sequence.len", &["@eigenvalues"]),
    ("minimum", &["@eigenvalues", "-"]),
    ("maximum", &["@eigenvalues", "-"]),
    ("contains", &["@eigenspace", "Vector(1, 0)"]),
    ("eigenvalue", &["@eigenspace"]),
    ("algebraic_multiplicity", &["@eigenspace"]),
    ("basis", &["@eigenspace"]),
    ("dimension", &["@eigenspace"]),
    ("eigenvector_matrix", &["@eigen"]),
    ("diagonal_matrix", &["@eigen"]),
    ("jordan.p", &["@jordan"]),
    ("jordan.j", &["@jordan"]),
    ("decomposition.factor", &["@qr", "'Q"]),
    ("decomposition.factor", &["@lu_case", "'L"]),
    ("decomposition.kind_of", &["@lu"]),
    ("decomposition.solve", &["@lu", "matrix((0,),)"]),
    ("rotation.axis_angle", &["Vector(0, 0, 1/y)", "0"]),
    (
        "rotation.from_to",
        &["Vector(1/y, 0, 0)", "Vector(1, 0, 0)"],
    ),
    (
        "rotation.from_reflections",
        &["Vector(1/y, 0, 0)", "Vector(1, 0, 0)"],
    ),
    ("rotation.inverse", &["@rotation"]),
    ("rotation.to_matrix", &["@rotation"]),
    ("rotation.to_matrix", &["@still"]),
    ("rotation.linear", &["@still"]),
    ("rotation.angle", &["@rotation"]),
    ("rotation.angle", &["@still"]),
    ("rotation.axis", &["@rotation"]),
    ("rotation.to_quaternion", &["@rotation"]),
    ("rotation.to_quaternion", &["@still"]),
    ("rotation.to_axis_angle", &["@rotation"]),
    ("rotation.to_euler", &["@rotation", "'zyz", "'moving"]),
    ("rotation.to_reflections", &["@still", "-"]),
    ("rotation.slerp", &["@still", "@rotation", "0"]),
    ("rotation.translation", &["@rotation"]),
    ("rotation.to_homogeneous_matrix", &["@rotation"]),
    ("rotation_apply", &["@rotation", "Vector(0, 0, 0)"]),
    ("rotation_apply", &["@rotation", "Vector(0, 0, 1)"]),
    ("rigid_transform", &["@rotation", "Vector(0, 0, 0)"]),
    ("rigid_transform.inverse", &["@rigid"]),
    ("rigid_transform.rotation", &["@moved"]),
    ("rigid_transform.translation", &["@rigid"]),
    ("rigid_transform.linear", &["@moved"]),
    ("rigid_transform.to_homogeneous_matrix", &["@rigid"]),
    ("rigid_transform_apply", &["@moved", "Vector(1, 0, 0)"]),
    ("affine_transform.linear", &["@affine"]),
    ("affine_transform.translation", &["@affine"]),
    ("affine_transform.to_homogeneous_matrix", &["@affine"]),
    ("affine_transform.inverse", &["@affine"]),
    ("affine_transform_apply", &["@affine", "Vector(0, 1)"]),
    ("transform_apply_collection", &["@affine", "[Vector(0, 1)]"]),
    ("frame.parent", &["@frame"]),
    ("frame.origin", &["@frame"]),
    ("frame.axis", &["@frame", "#0"]),
    ("frame.x_axis", &["@frame"]),
    ("frame.y_axis", &["@frame"]),
    ("frame.z_axis", &["@frame"]),
    ("frame.pose_in", &["@frame", "-"]),
    ("no_limit.left", &["@no_limit"]),
    ("no_limit.right", &["@no_limit"]),
];

/// The argument lists tried for one place of the undefined value.
const MAXIMUM_ATTEMPTS: usize = 48;
/// The time for one call. A call that needs more counts as not compared.
const TIME: Duration = Duration::from_secs(1);

/// What a type can be given: values defined everywhere, and values
/// undefined at `y = 0`.
#[derive(Default)]
struct Choices {
    defined: Vec<Value>,
    undefined: Vec<Value>,
}

struct Pool {
    y: Expr,
    zero: Expr,
    scalars: Choices,
    conditions: Choices,
    rows: Choices,
}

impl Pool {
    fn new(ctx: &Ctx<'_>) -> Result<Pool, Error> {
        let parse = |text: &str| ctx.parse(text, Default::default());
        let values = |texts: &[&str]| {
            texts
                .iter()
                .map(|text| parse(text).map(Value::Expr))
                .collect::<Result<Vec<_>, _>>()
        };
        let (x, zero) = (parse("x")?, parse("0")?);
        let mut scalars = Choices {
            defined: values(&["x", "2"])?,
            undefined: Vec::new(),
        };
        let matrix = |entries: &[&[&str]]| -> Result<Value, Error> {
            let rows = entries
                .iter()
                .map(|row| row.iter().map(|entry| parse(entry)).collect())
                .collect::<Result<Vec<Vec<Expr>>, Error>>()?;
            ctx.matrix(&rows, Default::default()).map(Value::Expr)
        };
        scalars.defined.push(matrix(&[&["1", "2"], &["3", "4"]])?);
        scalars.defined.extend(values(&["Vector(1, 2)"])?);
        let mut rows = Choices::default();
        let row = |items: [Expr; 2]| Value::List(items.map(Value::Expr).to_vec());
        rows.defined.push(Value::List(vec![row([x, zero])]));
        // The value alone, beside a symbol, as a polynomial that cancels,
        // and as an entry that elimination or a product removes.
        for atom in ["1/y", "log(y)"] {
            scalars.undefined.extend(values(&[
                atom,
                &format!("x + {atom}"),
                &format!("Vector({atom}, 0)"),
            ])?);
            scalars.undefined.extend([
                matrix(&[&[atom]])?,
                matrix(&[&[atom, "0"], &["0", "1"]])?,
                matrix(&[&["0", atom], &["0", "0"]])?,
                matrix(&[&["1", atom], &["0", "2"]])?,
            ]);
            let atom = parse(atom)?;
            scalars.undefined.push(Value::Expr(hidden_one(ctx, atom)?));
            rows.undefined.push(Value::List(vec![row([atom, zero])]));
        }
        let reciprocal = parse("1/y")?;
        let square = parse("y^(-2)")?;
        let set = ctx.call_named(
            "finite_set",
            &[Value::List(vec![
                Value::Expr(zero),
                Value::Expr(reciprocal),
            ])],
        )?;
        let Value::Expr(set) = set else {
            panic!("a finite set is an expression")
        };
        use BuiltinFunction as F;
        let conditions = Choices {
            defined: values(&["x > 0"])?,
            undefined: vec![
                Value::Expr(ctx.construct_builtin(F::Less, &[square, zero])?),
                Value::Expr(ctx.construct_builtin(F::Element, &[zero, set])?),
                Value::Expr(ctx.construct_builtin(F::NotEqual, &[reciprocal, zero])?),
            ],
        };
        Ok(Pool {
            y: parse("y")?,
            zero,
            scalars,
            conditions,
            rows,
        })
    }

    /// `None` for a type this test doesn't build.
    fn choices(&self, parameter: &ParameterType) -> Option<Choices> {
        use ParameterType as P;
        let list = |choices: Choices| {
            let wrap = |values: Vec<Value>| values.into_iter().map(|v| Value::List(vec![v]));
            Choices {
                defined: wrap(choices.defined).collect(),
                undefined: wrap(choices.undefined).collect(),
            }
        };
        let only = |defined: Vec<Value>| Choices {
            defined,
            undefined: Vec::new(),
        };
        let scalars = || Choices {
            defined: self.scalars.defined.clone(),
            undefined: self.scalars.undefined.clone(),
        };
        Some(match parameter {
            P::Expression | P::ExpressionOrTuple => scalars(),
            P::Condition => Choices {
                defined: self.conditions.defined.clone(),
                undefined: self.conditions.undefined.clone(),
            },
            P::MatrixInput => Choices {
                defined: self.rows.defined.clone(),
                undefined: self.rows.undefined.clone(),
            },
            P::Bool => only(vec![Value::Bool(false)]),
            P::Integer => only(
                [1, 2, 0]
                    .map(|n| Value::Integer(Integer::from_i64(n)))
                    .to_vec(),
            ),
            P::Text => only(vec![Value::Text("x".into())]),
            P::Nothing => only(vec![Value::Nothing]),
            P::Choice(names) => only(names.iter().map(|&n| Value::Text(n.into())).collect()),
            P::List(item) => list(self.choices(item)?),
            P::Mapping(from, to) => {
                let from = self.choices(from)?.defined.into_iter().next()?;
                let to = self.choices(to)?;
                let pair = |v: Value| Value::List(vec![Value::List(vec![from.clone(), v])]);
                Choices {
                    defined: to.defined.into_iter().map(pair).collect(),
                    undefined: to.undefined.into_iter().map(pair).collect(),
                }
            }
            P::Optional(inner) => Choices {
                defined: vec![Value::Nothing],
                undefined: self
                    .choices(inner)
                    .map_or_else(Vec::new, |choices| choices.undefined),
            },
            _ => return None,
        })
    }
}

/// `(u + 1)² − u² − 2u`, which is 1 wherever `u` has a value.
fn hidden_one(ctx: &Ctx<'_>, u: Expr) -> Result<Expr, Error> {
    let (one, two) = (integer(ctx, 1)?, integer(ctx, 2)?);
    let square = ctx.power(ctx.add(u, one)?, two)?;
    let rest = ctx.add(ctx.power(u, two)?, ctx.multiply(two, u)?)?;
    ctx.add(square, ctx.multiply(integer(ctx, -1)?, rest)?)
}

/// The argument lists with an undefined value at `position`.
fn argument_lists(parameters: &[Choices], position: usize) -> Vec<Vec<Value>> {
    let mut lists = Vec::new();
    for probe in &parameters[position].undefined {
        // Enough for every pair of the other arguments.
        let mut partial = vec![Vec::with_capacity(parameters.len())];
        for (i, choices) in parameters.iter().enumerate() {
            let options = if i == position {
                std::slice::from_ref(probe)
            } else {
                choices.defined.as_slice()
            };
            partial = partial
                .iter()
                .flat_map(|list: &Vec<Value>| {
                    options.iter().map(move |option| {
                        let mut list = list.clone();
                        list.push(option.clone());
                        list
                    })
                })
                .take(MAXIMUM_ATTEMPTS)
                .collect();
        }
        lists.extend(partial);
    }
    lists
}

/// An argument as the tables write it: `-` for none, `'text`, `#integer`,
/// `@object`, `[a; b]` for a list, or else an expression.
fn written(ctx: &Ctx<'_>, objects: &BTreeMap<&str, Value>, text: &str) -> Result<Value, Error> {
    if text == "-" {
        return Ok(Value::Nothing);
    }
    if text.starts_with('@') {
        return Ok(objects[text].clone());
    }
    if let Some(text) = text.strip_prefix('\'') {
        return Ok(Value::Text(text.into()));
    }
    if let Some(number) = text.strip_prefix('#') {
        return Ok(Value::Integer(Integer::from_i64(number.parse().unwrap())));
    }
    if let Some(items) = text.strip_prefix('[').and_then(|t| t.strip_suffix(']')) {
        let items = items.split("; ").map(|item| written(ctx, objects, item));
        return Ok(Value::List(items.collect::<Result<_, _>>()?));
    }
    ctx.parse(text, Default::default()).map(Value::Expr)
}

/// Whether `e` has a value, now that `y` is 0. `None` if that isn't known.
fn is_defined(ctx: &Ctx<'_>, e: Expr) -> Result<Option<bool>, Error> {
    // A container has a value where all its parts have one.
    const CONTAINERS: [&str; 7] = [
        "matrix",
        "symmetric_matrix",
        "Vector",
        "subspace",
        "row_subspace",
        "column_subspace",
        "row_reduction",
    ];
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
        && (function == BuiltinFunction::Tuple.id()
            || CONTAINERS
                .iter()
                .any(|name| ctx.registry().function(name) == Some(function)))
    {
        for &argument in arguments {
            if is_defined(ctx, argument)? != Some(true) {
                return Ok(None);
            }
        }
        return Ok(Some(true));
    }
    // A constant such as `∞` or `ℕ`.
    if let NodeView::Call { arguments: [], .. } = ctx.view(e)? {
        return Ok(Some(true));
    }
    let open = FactBits::HAS_PARTIAL | FactBits::HAS_PENDING;
    Ok((!ctx.facts(e)?.bits.contains(open)).then_some(true))
}

/// The same for the whole result: a list needs all its items. An empty list
/// says nothing.
fn defined_at_zero(ctx: &Ctx<'_>, pool: &Pool, result: &Value) -> Result<Option<bool>, Error> {
    match result {
        Value::Expr(e) => {
            let e = ctx.force(*e)?;
            match verin_rewriting::substitute(ctx, e, &[(pool.y, pool.zero)]) {
                Ok(at_zero) => is_defined(ctx, at_zero),
                Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => Ok(Some(false)),
                Err(error) => Err(error),
            }
        }
        Value::List(items) => {
            let mut all = (!items.is_empty()).then_some(true);
            for item in items {
                match defined_at_zero(ctx, pool, item)? {
                    Some(true) => {}
                    Some(false) => return Ok(Some(false)),
                    None => all = None,
                }
            }
            Ok(all)
        }
        _ => Ok(None),
    }
}

/// A value as text, for a message.
fn shown(ctx: &Ctx<'_>, value: &Value) -> Result<String, Error> {
    Ok(match value {
        // Cases that nobody has asked for yet have no text.
        Value::Expr(e) => ctx
            .to_text(*e, Default::default())
            .unwrap_or_else(|error| format!("({error})")),
        Value::List(items) => {
            let items = items.iter().map(|item| shown(ctx, item));
            format!("[{}]", items.collect::<Result<Vec<_>, _>>()?.join(", "))
        }
        other => format!("{other:?}"),
    })
}

fn is_bare(result: &Value) -> bool {
    match result {
        Value::Bool(_) | Value::Integer(_) | Value::Truth(Truth::True | Truth::False) => true,
        Value::List(items) => !items.is_empty() && items.iter().all(is_bare),
        _ => false,
    }
}

fn names(entries: &[(&'static str, &str)]) -> BTreeSet<&'static str> {
    for (name, reason) in entries {
        assert!(!reason.is_empty(), "`{name}` is listed without a reason");
    }
    entries.iter().map(|&(name, _)| name).collect()
}

#[test]
fn the_undefined_values_are_undefined_at_zero() {
    with_ctx(|ctx| {
        let pool = Pool::new(ctx)?;
        for choices in [&pool.scalars, &pool.conditions, &pool.rows] {
            for value in &choices.undefined {
                assert_eq!(
                    defined_at_zero(ctx, &pool, value)?,
                    Some(false),
                    "{value:?}"
                );
            }
        }
        Ok(())
    });
}

#[test]
fn every_entry_names_a_declared_operation() {
    let _test = verin_test_support::start();
    let declared = verin::declared_operations();
    for (name, _) in DEFINED_MORE_WIDELY
        .iter()
        .chain(BARE_ANSWERS)
        .chain(NOT_REACHED)
    {
        let found = match name.strip_suffix('.') {
            Some(_) => declared.iter().any(|d| d.starts_with(name)),
            None => declared.contains(name),
        };
        assert!(found, "`{name}` is listed but not declared");
    }
}

/// What the calls of the operations gave.
#[derive(Default)]
struct Outcomes<'a> {
    /// Results that exist where an argument doesn't, with the call.
    lost: BTreeMap<&'a str, String>,
    bare: BTreeSet<&'a str>,
    compared: BTreeSet<&'a str>,
    /// What the other operations gave instead.
    others: BTreeMap<&'a str, String>,
}

impl<'a> Outcomes<'a> {
    fn add(
        &mut self,
        ctx: &Ctx<'_>,
        pool: &Pool,
        name: &'a str,
        arguments: &[Value],
        call: impl FnOnce(&Ctx<'_>) -> Result<Value, Error>,
    ) -> Result<(), Error> {
        let outcome = ctx.with_time_budget(TIME, |ctx| {
            let result = call(ctx)?;
            let defined = defined_at_zero(ctx, pool, &result)?;
            Ok::<_, Error>((result, defined))
        });
        let (result, defined) = match outcome {
            Ok(found) => found,
            // A call that fails everywhere is undefined.
            Err(error) => {
                if matches!(error.kind, ErrorKind::Undefined { .. }) {
                    self.compared.insert(name);
                }
                self.others.entry(name).or_insert(error.to_string());
                return Ok(());
            }
        };
        if is_bare(&result) {
            self.bare.insert(name);
            self.compared.insert(name);
        } else if let Some(defined) = defined {
            self.compared.insert(name);
            if defined && !self.lost.contains_key(name) {
                let arguments = shown(ctx, &Value::List(arguments.to_vec()))?;
                let example = format!("{name}{arguments} = {}", shown(ctx, &result)?);
                self.lost.insert(name, example);
            }
        } else {
            self.others.entry(name).or_insert(shown(ctx, &result)?);
        }
        Ok(())
    }
}

/// Every operation whose signature allows it, with each kind of undefined
/// value in each place. Returns the operations that can take one.
fn call_by_signature<'a>(
    ctx: &Ctx<'_>,
    pool: &Pool,
    outcomes: &mut Outcomes<'a>,
) -> Result<BTreeSet<&'a str>, Error> {
    let mut concerned = BTreeSet::new();
    for name in verin::declared_operations() {
        let signature = verin::operation_signature(name).unwrap();
        let choices: Option<Vec<Choices>> = signature
            .parameters
            .iter()
            .map(|parameter| pool.choices(parameter))
            .collect();
        let Some(choices) = choices else {
            // A required argument of a type this test doesn't build.
            concerned.insert(name);
            continue;
        };
        if choices.iter().all(|choice| choice.undefined.is_empty()) {
            // No argument can be undefined.
            continue;
        }
        concerned.insert(name);
        let operation = ctx.operation(name).unwrap();
        for position in 0..choices.len() {
            for arguments in argument_lists(&choices, position) {
                outcomes.add(ctx, pool, name, &arguments, |ctx| {
                    ctx.call(operation, &arguments)
                })?;
            }
        }
    }
    Ok(concerned)
}

/// The calls of [`WRITTEN`]. Each has to give a result.
fn call_written<'a>(ctx: &Ctx<'_>, pool: &Pool, outcomes: &mut Outcomes<'a>) -> Result<(), Error> {
    let reals = ctx.parse("Reals", Default::default())?;
    let real = SymbolOptions {
        domain: Some(reals),
        ..Default::default()
    };
    ctx.symbol("r", real)?;
    let mut objects = BTreeMap::new();
    let mut makers = BTreeMap::new();
    let read = |objects: &BTreeMap<&str, Value>, arguments: &[&str]| {
        let arguments = arguments.iter().map(|text| written(ctx, objects, text));
        arguments.collect::<Result<Vec<_>, Error>>()
    };
    for &(object, name, arguments) in OBJECTS {
        let arguments = read(&objects, arguments)?;
        let result = match ctx.call_named(name, &arguments)? {
            Value::List(mut items) => items.swap_remove(0),
            result => result,
        };
        makers.insert(object, name);
        objects.insert(object, result);
    }
    for &(name, texts) in WRITTEN {
        let arguments = read(&objects, texts)?;
        let result = ctx.call_named(name, &arguments)?;
        // An operation that defers its cases answers through the one that
        // selects them.
        if matches!(name, "matrix_generic" | "sequence.prefix") {
            let same = result.clone();
            outcomes.add(ctx, pool, makers[texts[0]], &arguments, |_| Ok(same))?;
        }
        outcomes.add(ctx, pool, name, &arguments, |_| Ok(result))?;
    }
    Ok(())
}

#[test]
#[ignore = "slow: every operation on many small argument lists"]
fn no_result_is_defined_where_an_input_is_not() {
    with_ctx(|ctx| {
        let pool = Pool::new(ctx)?;
        let mut outcomes = Outcomes::default();
        let concerned = call_by_signature(ctx, &pool, &mut outcomes)?;
        call_written(ctx, &pool, &mut outcomes)?;
        let Outcomes {
            lost,
            bare,
            compared,
            others,
        } = outcomes;
        let mut problems: Vec<String> = Vec::new();
        let allowed = names(DEFINED_MORE_WIDELY);
        for (name, example) in &lost {
            if !allowed.contains(name) {
                problems.push(format!("lost condition: {example}"));
            }
        }
        for name in allowed.iter().filter(|name| !lost.contains_key(*name)) {
            problems.push(format!("`{name}` no longer needs DEFINED_MORE_WIDELY"));
        }
        let allowed = names(BARE_ANSWERS);
        for name in bare.difference(&allowed) {
            problems.push(format!("`{name}` answers without room for a condition"));
        }
        for name in allowed.difference(&bare) {
            problems.push(format!("`{name}` no longer needs BARE_ANSWERS"));
        }
        let allowed = names(NOT_REACHED);
        let covers = |entry: &str, name: &str| {
            entry == name || (entry.ends_with('.') && name.starts_with(entry))
        };
        let not_reached: Vec<&str> = concerned.difference(&compared).copied().collect();
        for name in &not_reached {
            if !allowed.iter().any(|entry| covers(entry, name)) {
                let other = others.get(name).map_or("no call", String::as_str);
                problems.push(format!("`{name}` was never compared: {other}"));
            }
        }
        for entry in &allowed {
            if !not_reached.iter().any(|name| covers(entry, name)) {
                problems.push(format!("`{entry}` no longer needs NOT_REACHED"));
            }
        }
        assert!(problems.is_empty(), "{problems:#?}");
        Ok(())
    });
}

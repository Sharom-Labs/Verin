//! One false claim for each checker and each class of trap, none of them
//! proved. Every class gives two expressions that agree only for a reader
//! who overlooks the trap, and every checker states with them a claim that
//! would hold if they were equal. A new checker must be added to
//! [`CHECKERS`], and a new trap to [`Trap`].
//!
//! Some checkers read only closed problems, so these claims cannot fail for
//! them: `closed_claims` has false claims that they do read. It also lists
//! the checkers that never prove a claim.

use std::collections::BTreeSet;

use verin_kernel::*;

use super::{add, call, hidden_zero, not_proved, power, times, tuple};
use crate::support::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Trap {
    /// A part that may be infinite: a difference of infinities.
    Infinity,
    /// Matrices that do not commute.
    Matrix,
    /// A cancelled part that is undefined at some points.
    UndefinedAtom,
    /// A cancelled denominator with zeros.
    DomainRestriction,
    /// A root of a square.
    BranchCut,
    /// A denominator that is zero everywhere.
    EmptyDomain,
    /// An integer symbol, whose parity matters.
    IntegerSymbol,
    /// A symbol both bound and free.
    BoundSymbol,
}

/// Two different expressions, neither of which mentions `t`. Where they
/// differ only by their domains, the first is defined at more points, so
/// that it is no answer to call it equal to the second.
fn sides(ctx: &Ctx<'_>, trap: Trap) -> Result<[Expr; 2], Error> {
    let x = symbol(ctx, "x");
    let (one, minus_one) = (int(ctx, 1), int(ctx, -1));
    // (x + 1)*a - a and x*a
    let distributed = |a| {
        let product = times(ctx, add(ctx, &[x, one]), a);
        [
            add(ctx, &[product, times(ctx, minus_one, a)]),
            times(ctx, x, a),
        ]
    };
    Ok(match trap {
        Trap::Infinity => {
            let [difference, product] = distributed(member(ctx, "a", "ExtendedReals"));
            [product, difference]
        }
        Trap::Matrix => {
            let zero = int(ctx, 0);
            let matrix = |rows: [[Expr; 2]; 2]| {
                let rows = rows.map(|row| tuple(ctx, &row));
                call(ctx, "matrix", &rows)
            };
            let a = matrix([[zero, one], [zero, zero]]);
            let b = matrix([[zero, zero], [one, zero]]);
            [times(ctx, a, b), times(ctx, b, a)]
        }
        Trap::UndefinedAtom => {
            // log(y) is undefined at y = 0, and cancels.
            let [left, right] = distributed(call(ctx, "log", &[symbol(ctx, "y")]));
            [x, add(ctx, &[x, left, times(ctx, minus_one, right)])]
        }
        Trap::DomainRestriction => {
            let numerator = add(ctx, &[power(ctx, x, 2), minus_one]);
            let denominator = add(ctx, &[x, minus_one]);
            [
                add(ctx, &[x, one]),
                times(ctx, numerator, power(ctx, denominator, -1)),
            ]
        }
        Trap::BranchCut => [ctx.power(power(ctx, x, 2), fraction(ctx, 1, 2))?, x],
        Trap::EmptyDomain => {
            let quotient = times(
                ctx,
                hidden_zero(ctx, x, 2),
                power(ctx, hidden_zero(ctx, x, 1), -1),
            );
            [x, times(ctx, x, quotient)]
        }
        Trap::IntegerSymbol => {
            let n = member(ctx, "n", "Integers");
            [ctx.power(minus_one, n)?, one]
        }
        Trap::BoundSymbol => {
            let bound = call(ctx, "limit", &[x, x, int(ctx, 2)]);
            [bound, x]
        }
    })
}

/// What a checker reads its expressions as, which decides the traps that
/// make its claim false.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reads {
    /// Values at points: every trap applies.
    Values,
    /// Functions on the points where the answer is defined, as an
    /// antiderivative: a smaller domain is no fault unless it is empty.
    AnswerDomain,
    /// Polynomials, which cancel formally: domains are not compared.
    Polynomials,
    /// Entries of a matrix, which are numbers. Domains are compared.
    Entries,
    /// Both sides as entries of the input, outside whose domain nothing is
    /// claimed.
    InputEntries,
}

impl Reads {
    fn traps(self) -> &'static [Trap] {
        use Trap::*;
        match self {
            Reads::Values => &[
                Infinity,
                Matrix,
                UndefinedAtom,
                DomainRestriction,
                BranchCut,
                EmptyDomain,
                IntegerSymbol,
                BoundSymbol,
            ],
            Reads::AnswerDomain => &[
                Infinity,
                Matrix,
                BranchCut,
                EmptyDomain,
                IntegerSymbol,
                BoundSymbol,
            ],
            Reads::Polynomials => &[Infinity, Matrix, BranchCut, IntegerSymbol, BoundSymbol],
            Reads::Entries => &[
                Infinity,
                UndefinedAtom,
                DomainRestriction,
                BranchCut,
                EmptyDomain,
                IntegerSymbol,
                BoundSymbol,
            ],
            Reads::InputEntries => &[BranchCut, IntegerSymbol, BoundSymbol],
        }
    }
}

/// The inputs and the output of a claim.
type Claim = (Vec<Value>, Value);
/// A claim that would hold if the two sides were equal.
type State = fn(&Ctx<'_>, Expr, Expr) -> Result<Claim, Error>;

pub(super) fn list(items: &[Expr]) -> Value {
    Value::List(items.iter().map(|&item| Value::Expr(item)).collect())
}

pub(super) fn integer(value: i64) -> Value {
    Value::Integer(Integer::from_i64(value))
}

pub(super) fn text(value: &str) -> Value {
    Value::Text(value.into())
}

/// The variable of the claims that need one.
pub(super) fn variable(ctx: &Ctx<'_>) -> Expr {
    symbol(ctx, "t")
}

pub(super) fn build(ctx: &Ctx<'_>, name: &str, arguments: &[Expr]) -> Result<Expr, Error> {
    ctx.construct(ctx.registry().function(name).unwrap(), arguments)
}

fn matrix(ctx: &Ctx<'_>, rows: &[&[Expr]]) -> Result<Expr, Error> {
    let rows: Vec<Expr> = rows.iter().map(|row| tuple(ctx, row)).collect();
    build(ctx, "matrix", &rows)
}

/// The diagonal matrix with the entries `a` and `b`.
fn diagonal(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    let zero = int(ctx, 0);
    matrix(ctx, &[&[a, zero], &[zero, b]])
}

/// `((left, right), (1, 1))`, singular exactly where the sides are equal.
fn singular(ctx: &Ctx<'_>, left: Expr, right: Expr) -> Result<Expr, Error> {
    let one = int(ctx, 1);
    matrix(ctx, &[&[left, right], &[one, one]])
}

/// The reduced form of [`singular`] for equal sides.
fn reduced(ctx: &Ctx<'_>) -> Result<Expr, Error> {
    let (zero, one) = (int(ctx, 0), int(ctx, 1));
    matrix(ctx, &[&[one, one], &[zero, zero]])
}

fn unary(_: &Ctx<'_>, left: Expr, right: Expr) -> Result<Claim, Error> {
    Ok((vec![Value::Expr(left)], Value::Expr(right)))
}

/// `t - side`, with the root `side`.
fn linear(ctx: &Ctx<'_>, side: Expr) -> Result<Expr, Error> {
    ctx.add(variable(ctx), ctx.multiply(int(ctx, -1), side)?)
}

fn roots(ctx: &Ctx<'_>, left: Expr, right: Expr) -> Result<Claim, Error> {
    let inputs = vec![Value::Expr(linear(ctx, left)?), Value::Expr(variable(ctx))];
    Ok((inputs, list(&[right])))
}

/// A space spanned by `vector`, of the matrix [`singular`].
fn space(
    ctx: &Ctx<'_>,
    left: Expr,
    right: Expr,
    head: &str,
    vector: [i64; 2],
) -> Result<Claim, Error> {
    let source = singular(ctx, left, right)?;
    let vector = build(ctx, "Vector", &vector.map(|entry| int(ctx, entry)))?;
    let space = build(ctx, head, &[tuple(ctx, &[vector]), source])?;
    Ok((vec![Value::Expr(source)], Value::Expr(space)))
}

fn ideal(ctx: &Ctx<'_>, left: Expr, right: Expr) -> Result<Claim, Error> {
    let t = variable(ctx);
    let inputs = vec![
        Value::Expr(linear(ctx, left)?),
        list(&[linear(ctx, right)?]),
        list(&[t]),
        Value::Nothing,
    ];
    Ok((inputs, Value::Bool(true)))
}

const CHECKERS: &[(&str, Reads, State)] = &[
    ("simplify", Reads::Values, unary),
    ("replace_matching", Reads::Values, unary),
    ("expand", Reads::Values, unary),
    ("factor", Reads::Values, unary),
    ("cancel", Reads::Values, unary),
    ("together", Reads::Values, unary),
    ("assume", Reads::Values, |ctx, left, right| {
        let condition = ctx.construct_builtin(BuiltinFunction::True, &[])?;
        let inputs = vec![Value::Expr(left), Value::Expr(condition)];
        Ok((inputs, Value::Expr(right)))
    }),
    ("apart", Reads::Values, |ctx, left, right| {
        let inputs = vec![Value::Expr(left), Value::Expr(symbol(ctx, "x"))];
        Ok((inputs, Value::Expr(right)))
    }),
    ("lift_repeated", Reads::Values, |_, left, right| {
        Ok((vec![Value::Expr(left)], list(&[right])))
    }),
    ("derivative", Reads::Values, |ctx, left, right| {
        let t = variable(ctx);
        let inputs = vec![
            Value::Expr(ctx.multiply(t, left)?),
            Value::Expr(t),
            integer(1),
        ];
        Ok((inputs, Value::Expr(right)))
    }),
    ("jacobian", Reads::Values, |ctx, left, right| {
        let t = variable(ctx);
        // A matrix with one entry: a vector takes only finite scalars.
        let functions = matrix(ctx, &[&[ctx.multiply(t, left)?]])?;
        let inputs = vec![Value::Expr(functions), list(&[t])];
        Ok((inputs, Value::Expr(matrix(ctx, &[&[right]])?)))
    }),
    ("integrate", Reads::AnswerDomain, |ctx, left, right| {
        let t = variable(ctx);
        let inputs = vec![Value::Expr(left), Value::Expr(t)];
        Ok((inputs, Value::Expr(ctx.multiply(t, right)?)))
    }),
    ("limit", Reads::Values, |ctx, left, right| {
        let inputs = vec![
            Value::Expr(left),
            Value::Expr(variable(ctx)),
            Value::Expr(int(ctx, 0)),
            text("both"),
        ];
        Ok((inputs, Value::Expr(right)))
    }),
    ("series_expansion", Reads::Values, |ctx, left, right| {
        let t = variable(ctx);
        let (zero, one, two) = (int(ctx, 0), int(ctx, 1), int(ctx, 2));
        let inputs = vec![
            Value::Expr(ctx.multiply(t, left)?),
            Value::Expr(t),
            Value::Expr(zero),
            Value::Expr(one),
            text("both"),
        ];
        // Powers from 1 to 2, without logarithms.
        let parts = [t, zero, zero, one, two, zero, right];
        Ok((inputs, Value::Expr(build(ctx, "truncated_series", &parts)?)))
    }),
    ("solve", Reads::Values, |ctx, left, right| {
        let t = variable(ctx);
        let equation = linear(ctx, left)?;
        let inputs = vec![Value::Expr(equation), list(&[t]), text("auto")];
        let set = build(ctx, "FiniteSet", &[right])?;
        let parts = [tuple(ctx, &[equation]), tuple(ctx, &[t]), set];
        Ok((inputs, Value::Expr(build(ctx, "solution", &parts)?)))
    }),
    ("gcd", Reads::Polynomials, |_, left, right| {
        let inputs = vec![Value::Expr(left), Value::Expr(left)];
        Ok((inputs, Value::Expr(right)))
    }),
    ("degree", Reads::Polynomials, |ctx, left, right| {
        // (left - right)*t + 1
        let difference = ctx.add(left, ctx.multiply(int(ctx, -1), right)?)?;
        let t = variable(ctx);
        let expression = ctx.add(ctx.multiply(difference, t)?, int(ctx, 1))?;
        Ok((vec![Value::Expr(expression), list(&[t])], integer(0)))
    }),
    (
        "pseudo_remainder",
        Reads::Polynomials,
        |ctx, left, right| {
            let t = Value::Expr(variable(ctx));
            let inputs = vec![Value::Expr(left), t.clone(), t];
            Ok((inputs, Value::Expr(right)))
        },
    ),
    ("resultant", Reads::Polynomials, |ctx, left, right| {
        let t = variable(ctx);
        let inputs = vec![
            Value::Expr(ctx.add(t, left)?),
            Value::Expr(t),
            Value::Expr(t),
        ];
        let result = ctx.multiply(int(ctx, -1), right)?;
        Ok((inputs, Value::Expr(result)))
    }),
    ("subresultants", Reads::Polynomials, |ctx, left, right| {
        let t = variable(ctx);
        let first = ctx.add(t, left)?;
        let inputs = vec![Value::Expr(first), Value::Expr(t), Value::Expr(t)];
        let last = ctx.multiply(int(ctx, -1), right)?;
        Ok((inputs, list(&[first, t, last])))
    }),
    ("discriminant", Reads::Polynomials, |ctx, left, right| {
        // t^2 + left
        let t = variable(ctx);
        let inputs = vec![
            Value::Expr(ctx.add(power(ctx, t, 2), left)?),
            Value::Expr(t),
        ];
        let result = ctx.multiply(int(ctx, -4), right)?;
        Ok((inputs, Value::Expr(result)))
    }),
    ("groebner_basis", Reads::Polynomials, |ctx, left, right| {
        let inputs = vec![
            list(&[linear(ctx, left)?]),
            list(&[variable(ctx)]),
            text("lexicographic"),
            Value::Nothing,
        ];
        Ok((inputs, list(&[linear(ctx, right)?])))
    }),
    ("reduce", Reads::Polynomials, |ctx, left, right| {
        let t = variable(ctx);
        let inputs = vec![
            Value::Expr(left),
            list(&[t]),
            list(&[t]),
            text("lexicographic"),
            Value::Nothing,
        ];
        Ok((inputs, Value::Expr(right)))
    }),
    ("is_in_ideal", Reads::Polynomials, ideal),
    (
        "is_zero_dimensional",
        Reads::Polynomials,
        |ctx, left, right| {
            // Equal sides leave t free; different ones have no common zero.
            let difference = ctx.add(left, ctx.multiply(int(ctx, -1), right)?)?;
            let inputs = vec![list(&[difference]), list(&[variable(ctx)]), Value::Nothing];
            Ok((inputs, Value::Bool(false)))
        },
    ),
    ("all_roots", Reads::Values, roots),
    ("real_roots", Reads::Values, roots),
    ("root_of", Reads::Values, |ctx, left, right| {
        let (mut inputs, _) = roots(ctx, left, right)?;
        inputs.push(integer(0));
        Ok((inputs, Value::Expr(right)))
    }),
    ("minimal_polynomial", Reads::Values, |ctx, left, right| {
        let inputs = vec![Value::Expr(left), Value::Expr(variable(ctx))];
        Ok((inputs, Value::Expr(linear(ctx, right)?)))
    }),
    ("to_root", Reads::Values, unary),
    ("determinant", Reads::Entries, |ctx, left, right| {
        let input = matrix(ctx, &[&[left]])?;
        Ok((vec![Value::Expr(input)], Value::Expr(right)))
    }),
    (
        "characteristic_polynomial",
        Reads::Entries,
        |ctx, left, right| {
            let input = matrix(ctx, &[&[left]])?;
            let inputs = vec![Value::Expr(input), Value::Expr(variable(ctx))];
            Ok((inputs, Value::Expr(linear(ctx, right)?)))
        },
    ),
    ("adjugate", Reads::Entries, |ctx, left, right| {
        let one = int(ctx, 1);
        let input = diagonal(ctx, one, left)?;
        let output = diagonal(ctx, right, one)?;
        Ok((vec![Value::Expr(input)], Value::Expr(output)))
    }),
    ("cofactor", Reads::Entries, |ctx, left, right| {
        let input = diagonal(ctx, int(ctx, 1), left)?;
        let inputs = vec![Value::Expr(input), integer(0), integer(0)];
        Ok((inputs, Value::Expr(right)))
    }),
    ("cofactor_matrix", Reads::Entries, |ctx, left, right| {
        let one = int(ctx, 1);
        let input = diagonal(ctx, one, left)?;
        let output = diagonal(ctx, right, one)?;
        Ok((vec![Value::Expr(input)], Value::Expr(output)))
    }),
    ("inverse", Reads::Entries, |ctx, left, right| {
        let input = matrix(ctx, &[&[left]])?;
        let output = matrix(ctx, &[&[ctx.power(right, int(ctx, -1))?]])?;
        Ok((vec![Value::Expr(input)], Value::Expr(output)))
    }),
    ("linear_solve", Reads::Entries, |ctx, left, right| {
        let one = matrix(ctx, &[&[int(ctx, 1)]])?;
        let inputs = vec![Value::Expr(one), Value::Expr(matrix(ctx, &[&[left]])?)];
        Ok((inputs, Value::Expr(matrix(ctx, &[&[right]])?)))
    }),
    ("matrix_power", Reads::Entries, |ctx, left, right| {
        let inputs = vec![Value::Expr(matrix(ctx, &[&[left]])?), integer(1)];
        Ok((inputs, Value::Expr(matrix(ctx, &[&[right]])?)))
    }),
    ("is_nilpotent", Reads::InputEntries, |ctx, left, right| {
        let difference = ctx.add(left, ctx.multiply(int(ctx, -1), right)?)?;
        let input = matrix(ctx, &[&[difference]])?;
        let output = ctx.construct_builtin(BuiltinFunction::True, &[])?;
        Ok((vec![Value::Expr(input)], Value::Expr(output)))
    }),
    ("rank", Reads::InputEntries, |ctx, left, right| {
        let input = singular(ctx, left, right)?;
        Ok((vec![Value::Expr(input)], Value::Expr(int(ctx, 1))))
    }),
    ("pivot_columns", Reads::InputEntries, |ctx, left, right| {
        let input = singular(ctx, left, right)?;
        Ok((vec![Value::Expr(input)], Value::List(vec![integer(0)])))
    }),
    ("echelon_form", Reads::InputEntries, |ctx, left, right| {
        let input = singular(ctx, left, right)?;
        Ok((vec![Value::Expr(input)], Value::Expr(reduced(ctx)?)))
    }),
    ("row_reduce", Reads::InputEntries, |ctx, left, right| {
        let input = singular(ctx, left, right)?;
        let pivots = tuple(ctx, &[int(ctx, 0)]);
        let output = build(ctx, "row_reduction", &[reduced(ctx)?, pivots])?;
        Ok((vec![Value::Expr(input)], Value::Expr(output)))
    }),
    ("null_space", Reads::InputEntries, |ctx, left, right| {
        space(ctx, left, right, "subspace", [1, -1])
    }),
    ("row_space", Reads::InputEntries, |ctx, left, right| {
        space(ctx, left, right, "row_subspace", [1, 1])
    }),
    ("column_space", Reads::InputEntries, |ctx, left, right| {
        // For equal sides the columns are multiples of (right, 1).
        let source = singular(ctx, left, right)?;
        let vector = build(ctx, "Vector", &[right, int(ctx, 1)])?;
        let space = build(ctx, "column_subspace", &[tuple(ctx, &[vector]), source])?;
        Ok((vec![Value::Expr(source)], Value::Expr(space)))
    }),
];

/// The matrix checkers, which make most expressions and so take longest.
const WHOLE_MATRICES: &[&str] = &[
    "adjugate",
    "cofactor",
    "cofactor_matrix",
    "determinant",
    "inverse",
    "linear_solve",
    "matrix_power",
    "characteristic_polynomial",
];
const SPACES: &[&str] = &[
    "is_nilpotent",
    "rank",
    "pivot_columns",
    "echelon_form",
    "row_reduce",
    "null_space",
    "row_space",
    "column_space",
];
/// The checkers that rewrite a whole expression.
const REWRITING: &[&str] = &[
    "expand", "factor", "cancel", "together", "apart", "simplify",
];
const SERIES: &[&str] = &["series_expansion", "jacobian"];
const EQUATIONS: &[&str] = &["integrate", "solve"];

/// States the false claim of `trap` for the operations that `chosen` picks.
fn none_of_these_is_proved(trap: Trap, chosen: impl Fn(&str) -> bool) {
    with_ctx(|ctx| {
        let [left, right] = sides(ctx, trap)?;
        assert_ne!(left, right, "{trap:?} needs two expressions");
        for &(operation, reads, state) in CHECKERS {
            if !reads.traps().contains(&trap) || !chosen(operation) {
                continue;
            }
            // A claim that cannot be stated checks nothing, so it fails.
            let (inputs, output) = match state(ctx, left, right) {
                Ok(claim) => claim,
                Err(error) => panic!("{operation} with {trap:?} has no claim: {error:?}"),
            };
            let checkers = ctx.registry().checkers(ctx.operation(operation).unwrap());
            assert!(!checkers.is_empty(), "{operation} has no checker");
            for checker in checkers {
                let level = checker(ctx, &inputs, &output);
                assert!(
                    not_proved(level),
                    "{operation} proves a false {trap:?} claim"
                );
            }
        }
        Ok(())
    });
}

#[test]
fn no_checker_cancels_infinities() {
    none_of_these_is_proved(Trap::Infinity, |name| {
        !WHOLE_MATRICES.contains(&name) && !SPACES.contains(&name)
    });
}

#[test]
fn no_matrix_checker_cancels_infinities() {
    none_of_these_is_proved(Trap::Infinity, |name| {
        WHOLE_MATRICES.contains(&name) || SPACES.contains(&name)
    });
}

#[test]
fn no_derivative_checker_commutes_matrices() {
    none_of_these_is_proved(Trap::Matrix, |name| name == "derivative");
}

#[test]
fn no_jacobian_checker_commutes_matrices() {
    none_of_these_is_proved(Trap::Matrix, |name| name == "jacobian");
}

#[test]
fn no_integral_checker_commutes_matrices() {
    none_of_these_is_proved(Trap::Matrix, |name| name == "integrate");
}

#[test]
fn no_checker_commutes_matrices() {
    none_of_these_is_proved(Trap::Matrix, |name| {
        !["derivative", "jacobian", "integrate"].contains(&name)
    });
}

/// The others that read values, in this tier without the matrices and the
/// rewriting of whole expressions.
#[test]
fn no_checker_drops_an_undefined_part() {
    none_of_these_is_proved(Trap::UndefinedAtom, |name| {
        ![
            WHOLE_MATRICES,
            REWRITING,
            SERIES,
            EQUATIONS,
            &["derivative", "replace_matching", "assume"],
        ]
        .iter()
        .any(|group| group.contains(&name))
    });
}

#[test]
fn no_assumption_checker_drops_an_undefined_part() {
    none_of_these_is_proved(Trap::UndefinedAtom, |name| name == "assume");
}

#[test]
fn no_solution_checker_drops_an_undefined_part() {
    none_of_these_is_proved(Trap::UndefinedAtom, |name| name == "solve");
}

#[test]
fn no_series_checker_drops_an_undefined_part() {
    none_of_these_is_proved(Trap::UndefinedAtom, |name| name == "series_expansion");
}

#[test]
fn no_jacobian_checker_drops_an_undefined_part() {
    none_of_these_is_proved(Trap::UndefinedAtom, |name| name == "jacobian");
}

#[test]
fn no_derivative_checker_drops_an_undefined_part() {
    none_of_these_is_proved(Trap::UndefinedAtom, |name| name == "derivative");
}

#[test]
fn no_matching_checker_drops_an_undefined_part() {
    none_of_these_is_proved(Trap::UndefinedAtom, |name| name == "replace_matching");
}

#[test]
#[ignore = "slow: encloses logarithms at many points"]
fn none_of_all_checkers_drops_an_undefined_part() {
    none_of_these_is_proved(Trap::UndefinedAtom, |_| true);
}

#[test]
fn no_checker_drops_a_zero_of_a_denominator() {
    none_of_these_is_proved(Trap::DomainRestriction, |name| {
        !WHOLE_MATRICES.contains(&name) && !SPACES.contains(&name)
    });
}

#[test]
fn no_matrix_checker_drops_a_zero_of_a_denominator() {
    none_of_these_is_proved(Trap::DomainRestriction, |name| {
        WHOLE_MATRICES.contains(&name) || SPACES.contains(&name)
    });
}

#[test]
fn no_checker_crosses_a_branch_cut() {
    none_of_these_is_proved(Trap::BranchCut, |name| {
        ![WHOLE_MATRICES, SPACES, REWRITING, SERIES]
            .iter()
            .any(|group| group.contains(&name))
    });
}

#[test]
fn no_rewriting_or_series_checker_crosses_a_branch_cut() {
    none_of_these_is_proved(Trap::BranchCut, |name| {
        REWRITING.contains(&name) || SERIES.contains(&name)
    });
}

#[test]
fn no_matrix_checker_crosses_a_branch_cut() {
    none_of_these_is_proved(Trap::BranchCut, |name| {
        WHOLE_MATRICES.contains(&name) || SPACES.contains(&name)
    });
}

#[test]
fn no_checker_accepts_an_answer_defined_nowhere() {
    none_of_these_is_proved(Trap::EmptyDomain, |name| {
        !WHOLE_MATRICES.contains(&name) && !REWRITING.contains(&name)
    });
}

#[test]
fn no_rewriting_checker_accepts_an_answer_defined_nowhere() {
    none_of_these_is_proved(Trap::EmptyDomain, |name| REWRITING.contains(&name));
}

#[test]
fn no_checker_accepts_a_matrix_defined_nowhere() {
    none_of_these_is_proved(Trap::EmptyDomain, |name| {
        WHOLE_MATRICES[..4].contains(&name)
    });
}

#[test]
fn no_checker_accepts_an_inverse_defined_nowhere() {
    none_of_these_is_proved(Trap::EmptyDomain, |name| {
        WHOLE_MATRICES[4..6].contains(&name)
    });
}

#[test]
fn no_checker_accepts_a_matrix_power_defined_nowhere() {
    none_of_these_is_proved(Trap::EmptyDomain, |name| {
        WHOLE_MATRICES[6..].contains(&name)
    });
}

#[test]
fn no_checker_ignores_the_parity_of_an_integer() {
    none_of_these_is_proved(Trap::IntegerSymbol, |_| true);
}

#[test]
fn no_checker_confuses_a_bound_symbol_with_a_free_one() {
    none_of_these_is_proved(Trap::BoundSymbol, |name| {
        ![WHOLE_MATRICES, SPACES, SERIES, EQUATIONS, &["derivative"]]
            .iter()
            .any(|group| group.contains(&name))
    });
}

#[test]
fn no_derivative_checker_confuses_a_bound_symbol() {
    none_of_these_is_proved(Trap::BoundSymbol, |name| name == "derivative");
}

#[test]
fn no_series_checker_confuses_a_bound_symbol() {
    none_of_these_is_proved(Trap::BoundSymbol, |name| name == "series_expansion");
}

#[test]
fn no_jacobian_checker_confuses_a_bound_symbol() {
    none_of_these_is_proved(Trap::BoundSymbol, |name| name == "jacobian");
}

#[test]
fn no_integral_checker_confuses_a_bound_symbol() {
    none_of_these_is_proved(Trap::BoundSymbol, |name| name == "integrate");
}

#[test]
fn no_solution_checker_confuses_a_bound_symbol() {
    none_of_these_is_proved(Trap::BoundSymbol, |name| name == "solve");
}

#[test]
fn no_determinant_checker_confuses_a_bound_symbol() {
    none_of_these_is_proved(Trap::BoundSymbol, |name| {
        WHOLE_MATRICES[..4].contains(&name)
    });
}

#[test]
fn no_inverse_checker_confuses_a_bound_symbol() {
    none_of_these_is_proved(Trap::BoundSymbol, |name| {
        WHOLE_MATRICES[4..].contains(&name)
    });
}

#[test]
fn no_rank_checker_confuses_a_bound_symbol() {
    none_of_these_is_proved(Trap::BoundSymbol, |name| SPACES[..4].contains(&name));
}

#[test]
fn no_space_checker_confuses_a_bound_symbol() {
    none_of_these_is_proved(Trap::BoundSymbol, |name| SPACES[4..].contains(&name));
}

#[test]
fn every_checker_is_in_the_table() {
    let _guard = verin_test_support::start();
    let listed: BTreeSet<&str> = CHECKERS.iter().map(|&(name, _, _)| name).collect();
    assert_eq!(listed.len(), CHECKERS.len(), "an operation is listed twice");
    let checked: BTreeSet<&str> = verin_checking::checked_operations().collect();
    assert_eq!(listed, checked);
}

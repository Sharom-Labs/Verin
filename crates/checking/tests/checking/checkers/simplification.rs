//! Euler-coordinate checking through the public operation and certificate APIs.

use verin_checking::{check_step, record};
use verin_kernel::*;
use verin_parsing::parse;

use crate::support::*;

fn unary(ctx: &Ctx<'_>, name: &str, arg: Expr) -> Result<Expr, Error> {
    ctx.construct(ctx.registry().function(name).unwrap(), &[arg])
}

fn square(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.power(e, int(ctx, 2))
}

fn minus(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.multiply(int(ctx, -1), e)
}

fn exact_simplification(ctx: &Ctx<'_>, input: Expr, expected: Expr) -> Result<(), Error> {
    let (result, recording) = record(ctx, |ctx| simplify(ctx, input));
    let result = result?;
    assert_eq!(result, expected);
    let operation = ctx.operation("simplify").unwrap();
    let [checker] = ctx.registry().checkers(operation) else {
        panic!("expected a simplify checker");
    };
    assert_eq!(
        checker(ctx, &[Value::Expr(input)], &Value::Expr(result))?,
        EvidenceLevel::VerinProved
    );
    let (_, level) = recording.certify(ctx, result)?;
    assert_eq!(level, EvidenceLevel::VerinProved);
    Ok(())
}

// Individual inputs keep the operation plus certificate within the regular
// test budget. Names describe the public simplification being certified.
macro_rules! simplify_cases {
    ($($case:ident: $input:literal => $expected:literal),+ $(,)?) => { $(
        #[test]
        fn $case() {
            with_ctx(|ctx| {
                member(ctx, "t", "Reals");
                member(ctx, "p", "PositiveReals");
                exact_simplification(ctx, parse(ctx, $input, false)?, parse(ctx, $expected, false)?)
            });
        }
    )+ };
}
simplify_cases! {
    pythagorean: "sin(t)^2 + cos(t)^2" => "1",
    scaled_pythagorean: "3*sin(x)^2 + 3*cos(x)^2 + y" => "y + 3",
    rearranged_pythagorean: "1 - sin(x)^2" => "cos(x)^2",
    hyperbolic_pythagorean: "cosh(x)^2 - sinh(x)^2" => "1",
    cosine_double_angle: "cos(x)^2 - sin(x)^2" => "cos(2*x)",
    sine_double_angle: "2*sin(x)*cos(x)" => "sin(2*x)",
    tangent_ratio: "sin(x)/cos(x)" => "tan(x)",
    real_tangent_ratio: "sin(t)/cos(t)" => "tan(t)",
    exponential_product: "exp(x)*exp(y)" => "exp(x+y)",
    real_exponential_product: "exp(t)*exp(p)" => "exp(t+p)",
    rational_frequencies: "exp(x/2)*exp(-y/3)" => "exp(x/2-y/3)",
}

#[test]
fn cosine_doubling_ladders_check_endpoints_and_do_not_add_a_symbolic_pole() {
    with_ctx(|ctx| {
        let input = parse(ctx, "cos(6)*cos(3/2)*cos(3)", false)?;
        let correct = parse(ctx, "sin(12)/(8*sin(3/2))", false)?;
        let wrong = parse(ctx, "sin(6)/(8*sin(3/2))", false)?;
        assert!(verin_checking::exact_simplification(ctx, input, correct)?);
        assert!(!verin_checking::exact_simplification(ctx, input, wrong)?);
        let input = parse(ctx, "cos(x)*cos(2*x)", false)?;
        let with_pole = parse(ctx, "sin(4*x)/(4*sin(x))", false)?;
        assert!(!verin_checking::exact_simplification(
            ctx, input, with_pole
        )?);
        Ok(())
    });
}

#[test]
fn inverse_haversine_has_its_principal_branch_definition() {
    with_ctx(|ctx| {
        let expression = parse(ctx, "inverse_haversine(x)", false)?;
        let body = parse(ctx, "2*arcsin(sqrt(x))", false)?;
        assert!(verin_checking::exact_simplification(ctx, expression, body)?);
        // The inverse uses the principal square root, not its negation.
        let other_branch = parse(ctx, "2*arcsin(-sqrt(x))", false)?;
        assert!(!verin_checking::exact_simplification(
            ctx,
            expression,
            other_branch
        )?);
        Ok(())
    });
}

#[test]
fn tangent_poles_cannot_be_dropped() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let (s, c, t) = (
            unary(ctx, "sin", x)?,
            unary(ctx, "cos", x)?,
            unary(ctx, "tan", x)?,
        );
        assert_not_exact(check_step(ctx, &product_step(vec![t, c], s)));
        let guard = relation(ctx, BuiltinFunction::NotEqual, c, int(ctx, 0));
        assert_eq!(
            check_step(ctx, &product_step(vec![t, c], ctx.guarded(s, &[guard])?))?,
            EvidenceLevel::VerinProved
        );
        Ok(())
    });
}

#[test]
fn hyperbolic_tangent_matches_its_ratio_with_the_same_poles() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let (s, c, t) = (
            unary(ctx, "sinh", x)?,
            unary(ctx, "cosh", x)?,
            unary(ctx, "tanh", x)?,
        );
        let inverse = ctx.power(c, int(ctx, -1))?;
        assert_eq!(
            check_step(ctx, &product_step(vec![s, inverse], t))?,
            EvidenceLevel::VerinProved
        );
        Ok(())
    });
}

#[test]
#[ignore = "slow: rejecting two false identities also runs the numerical fallback"]
fn tangent_addition_checker_rejects_either_missing_constituent_pole() {
    with_ctx(|ctx| {
        let input = parse(ctx, "tanh(x+y)-tanh(x)/(1+tanh(x)*tanh(y))", false)?;
        let value = parse(ctx, "cosh(x)*sinh(y)/cosh(x+y)", false)?;
        let x_pole = parse(ctx, "cosh(x) != 0", false)?;
        let y_pole = parse(ctx, "cosh(y) != 0", false)?;
        let guarded = ctx.guarded(value, &[x_pole, y_pole])?;
        let operation = ctx.operation("simplify").unwrap();
        let [checker] = ctx.registry().checkers(operation) else {
            panic!("expected a simplify checker");
        };
        let check = |e| checker(ctx, &[Value::Expr(input)], &Value::Expr(e));
        assert_eq!(check(guarded)?, EvidenceLevel::VerinProved);
        for guard in [x_pole, y_pole] {
            assert_not_exact(check(ctx.guarded(value, &[guard])?));
        }
        Ok(())
    });
}

#[test]
fn nonvanishing_exponentials_are_units() {
    with_ctx(|ctx| {
        let u = parse(ctx, "x/2", false)?;
        let ex = unary(ctx, "exp", u)?;
        let inverse = unary(ctx, "exp", minus(ctx, u)?)?;
        assert_eq!(
            check_step(ctx, &product_step(vec![ex, inverse], int(ctx, 1)))?,
            EvidenceLevel::VerinProved
        );
        Ok(())
    });
}

fn product_step(arguments: Vec<Expr>, output: Expr) -> ConstructionStep {
    ConstructionStep {
        function: BuiltinFunction::Multiply.id(),
        arguments,
        output,
        conditions: Vec::new(),
        assumed: Vec::new(),
        theorems: Vec::new(),
    }
}

fn assert_not_exact(result: Result<EvidenceLevel, Error>) {
    match result {
        Ok(level) => assert_ne!(level, EvidenceLevel::VerinProved),
        Err(error) => assert!(
            matches!(error.kind, ErrorKind::ClaimRefuted { .. }),
            "{error:?}"
        ),
    }
}

fn trig_polynomial_property(seed: u64, perturbed: bool) {
    with_ctx(|ctx| {
        let mut state = seed;
        let mut random = || {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            (state >> 32) as i64 % 7 - 3
        };
        let x = symbol(ctx, "x");
        let u = ctx.add(
            ctx.multiply(fraction(ctx, random(), 2), x)?,
            fraction(ctx, random(), 3),
        )?;
        let (s, c) = (unary(ctx, "sin", u)?, unary(ctx, "cos", u)?);
        let (s2, c2) = (square(ctx, s)?, square(ctx, c)?);
        let p = ctx.add(
            ctx.multiply(int(ctx, random()), s2)?,
            ctx.multiply(int(ctx, random()), c)?,
        )?;
        let partition = ctx.add(s2, c2)?;
        let output = if perturbed {
            ctx.add(p, int(ctx, 1))?
        } else {
            p
        };
        let check = check_step(ctx, &product_step(vec![p, partition], output));
        if perturbed {
            assert_not_exact(check);
        } else {
            assert_eq!(check?, EvidenceLevel::VerinProved);
        }
        Ok(())
    });
}

// Separate runs keep the fixed property sample under the regular test budget.
macro_rules! properties {
    ($($proved:ident, $perturbed:ident = $seed:literal);+ $(;)?) => { $(
        #[test]
        fn $proved() { trig_polynomial_property($seed, false); }
        #[test]
        fn $perturbed() { trig_polynomial_property($seed, true); }
    )+ };
}
properties! {
    trig_polynomial_negative, perturbed_negative = 3;
    trig_polynomial_mixed, perturbed_mixed = 7;
    trig_polynomial_fractional, perturbed_fractional = 9;
    trig_polynomial_shifted, perturbed_shifted = 18;
}

#[test]
fn imaginary_argument_links_circular_and_hyperbolic_coordinates() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let i = parse(ctx, "I", false)?;
        let imaginary_argument = ctx.multiply(i, x)?;
        let output = ctx.multiply(i, unary(ctx, "sinh", x)?)?;
        let step = ConstructionStep {
            function: BuiltinFunction::Sin.id(),
            ..product_step(vec![imaginary_argument], output)
        };
        assert_eq!(check_step(ctx, &step)?, EvidenceLevel::VerinProved);
        Ok(())
    });
}

#[test]
fn zero_power_retains_the_base_domain() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let (c, t) = (unary(ctx, "cos", x)?, unary(ctx, "tan", x)?);
        let one = int(ctx, 1);
        let zero = int(ctx, 0);
        let mut step = ConstructionStep {
            function: BuiltinFunction::Power.id(),
            ..product_step(vec![t, zero], one)
        };
        assert_not_exact(check_step(ctx, &step));
        let guard = relation(ctx, BuiltinFunction::NotEqual, c, zero);
        step.output = ctx.guarded(one, &[guard])?;
        assert_eq!(check_step(ctx, &step)?, EvidenceLevel::VerinProved);
        Ok(())
    });
}

fn assert_exponents_out_of_scope(argument: &str) {
    with_ctx(|ctx| {
        let u = parse(ctx, argument, false)?;
        let exp = unary(ctx, "exp", u)?;
        let inverse = unary(ctx, "exp", minus(ctx, u)?)?;
        assert_not_exact(check_step(
            ctx,
            &product_step(vec![exp, inverse], int(ctx, 1)),
        ));
        Ok(())
    });
}

#[test]
fn nonlinear_exponents_keep_sampling_evidence() {
    assert_exponents_out_of_scope("x^2");
}

#[test]
fn logarithms_keep_sampling_evidence() {
    assert_exponents_out_of_scope("log(x)");
}

#[test]
fn nested_scales_and_a_constant_share_the_exponential_lattice() {
    with_ctx(|ctx| {
        // The outer half also scales the inner x/2. The other argument
        // has no fourths from which to infer that lattice denominator.
        let arg = parse(ctx, "(x/2 + 1)/2", false)?;
        let wave = unary(ctx, "exp", arg)?;
        let expected = parse(ctx, "exp(x/2 + 1)", false)?;
        assert_eq!(
            check_step(ctx, &product_step(vec![wave, wave], expected))?,
            EvidenceLevel::VerinProved
        );
        let wrong = parse(ctx, "exp(x + 1)", false)?;
        assert_not_exact(check_step(ctx, &product_step(vec![wave, wave], wrong)));
        Ok(())
    });
}

#[test]
#[ignore = "slow: expands the cross products for a guarded wave quotient"]
fn multiplicity_does_not_change_which_wave_poles_are_excluded() {
    with_ctx(|ctx| {
        let input = parse(ctx, "(exp(x)+1)^5/(exp(x)+1)^4+sin(y)/cos(y)", false)?;
        let value = parse(ctx, "exp(x)+1+tan(y)", false)?;
        let pole = parse(ctx, "exp(x) != -1", false)?;
        assert!(verin_checking::exact_simplification(
            ctx,
            input,
            ctx.guarded(value, &[pole])?
        )?);
        assert!(!verin_checking::exact_simplification(ctx, input, value)?);
        Ok(())
    });
}

#[test]
fn complex_coefficients_do_not_mask_a_wave_pole() {
    with_ctx(|ctx| {
        let input = parse(ctx, "((1+I)*cos(x))^2/(1+cos(2*x))", false)?;
        let value = parse(ctx, "I", false)?;
        let pole = parse(ctx, "cos(x) != 0", false)?;
        assert!(verin_checking::exact_simplification(
            ctx,
            input,
            ctx.guarded(value, &[pole])?
        )?);
        assert!(!verin_checking::exact_simplification(ctx, input, value)?);
        Ok(())
    });
}

#[test]
#[ignore = "slow: independently checks both inclusions of multivariate pole sets"]
fn repeated_rational_poles_can_be_represented_by_separate_guards() {
    with_ctx(|ctx| {
        let input = parse(ctx, "(x+y+1)^4/((x+y+1)^3*(x*y+2))", false)?;
        let value = parse(ctx, "(x+y+1)/(x*y+2)", false)?;
        let hole = parse(ctx, "x+y+1 != 0", false)?;
        let guarded = ctx.guarded(value, &[hole])?;
        assert!(verin_checking::exact_simplification(ctx, input, guarded)?);
        assert!(!verin_checking::exact_simplification(ctx, input, value)?);
        Ok(())
    });
}

#[test]
fn gaussian_coefficients_share_the_same_composite_wave_phase() {
    with_ctx(|ctx| {
        member(ctx, "a", "Complexes");
        member(ctx, "b", "Complexes");
        let left = parse(ctx, "1/tan((-1+2*I)*a*b)", false)?;
        let right = parse(ctx, "-I/tanh((2+I)*a*b)", false)?;
        assert!(verin_checking::exact_simplification(ctx, left, right)?);
        Ok(())
    });
}

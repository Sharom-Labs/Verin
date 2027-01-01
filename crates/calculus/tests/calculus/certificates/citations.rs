//! Check the operation certificate, not construction steps generated while
//! computing it. A reference to an additional, inapplicable rule is a bug too.
use crate::engine::*;
use crate::support::*;
use verin_checking::{RecordedStep, record};
use verin_format::theorems::is_known_theorem;

fn cites(ctx: &Ctx<'_>, input: &str, variable: &str, expected: &[&str]) -> Result<(), Error> {
    let e = parse(ctx, input);
    let (value, recording) = record(ctx, |ctx| derivative_of(ctx, e, variable, 1));
    value?;
    let steps = recording.steps();
    let certificate = steps
        .iter()
        .rev()
        .find_map(|step| match step {
            RecordedStep::Operation(op) => op.certificate.as_ref(),
            _ => None,
        })
        .unwrap();
    let mut actual: Vec<_> = certificate
        .cites
        .iter()
        .map(|t| {
            assert!(is_known_theorem(&t.0), "{}", t.0);
            t.0.strip_prefix("Verin.Rules.derivative").unwrap()
        })
        .collect();
    let mut wanted = expected.to_vec();
    wanted.push("Variable");
    actual.sort_unstable();
    wanted.sort_unstable();
    assert_eq!(actual, wanted, "{input}");
    Ok(())
}

macro_rules! cases {
    ($($test:ident: $expr:literal, $variable:literal => [$($rule:literal),+] ;)+) => {
        $(#[test]
        fn $test() {
            with_ctx(|ctx| {
                declare(ctx, &[("t", "Reals"), ("r", "Reals"), ("p", "PositiveReals"), ("n", "Integers")]);
                cites(ctx, $expr, $variable, &[$($rule),+])
            });
        })+
    };
}

cases! {
    log: "log(x)", "x" => ["LogSlitPlane"];
    positive_log: "log(p)", "p" => ["LogSlitPlane"];
    sqrt: "sqrt(x)", "x" => ["SqrtSlitPlane"];
    fractional: "x**(1/3)", "x" => ["ConstantExponentSlitPlane"];
    varying: "x**x", "x" => ["PowerSlitPlane"];
    fixed_base: "2**x", "x" => ["ConstantBase"];
    natural: "x**3", "x" => ["NaturalPower"];
    negative: "x**-3", "x" => ["IntegerPower"];
    integral_parameter: "x**n", "x" => ["NaturalPower", "IntegerPower"];
    arcsin: "arcsin(x)", "x" => ["ArcsinOffCut"];
    arccos: "arccos(x)", "x" => ["ArccosOffCut"];
    artanh: "artanh(x)", "x" => ["ArtanhOffCut"];
    arctan: "arctan(x)", "x" => ["ArctanOffCut"];
    arsinh: "arsinh(x)", "x" => ["ArsinhOffCut"];
    arcosh: "arcosh(x)", "x" => ["ArcoshOffCut"];
    phase: "phase(t + x)", "t" => ["Sum", "PhaseSlitPlane"];
    arctan_xy: "arctan(x=r, y=t)", "t" => ["ArctanXYOffCut"];
    fixed_y: "arctan(x=t, y=r)", "t" => ["ArctanXYFixedY"];
    zero_rate: "arctan(x=t, y=t)", "t" => ["ArctanXYZeroRate"];
    real_log: "log(t)", "t" => ["LogRealPath"];
    real_sqrt: "sqrt(t)", "t" => ["ConstantExponentRealPath"];
    real_varying: "t**t", "t" => ["PowerRealPath"];
    real_arcsin: "arcsin(t)", "t" => ["ArcsinRealPath"];
    real_arccos: "arccos(t)", "t" => ["ArccosRealPath"];
    real_artanh: "artanh(t)", "t" => ["ArtanhRealPath"];
    real_arcosh: "arcosh(t)", "t" => ["ArcoshRealPath"];
    error_function: "error_function(x)", "x" => ["ErrorFunction"];
    complementary_error_function: "complementary_error_function(x)", "x" => ["ComplementaryErrorFunction"];
    imaginary_error_function: "imaginary_error_function(x)", "x" => ["ImaginaryErrorFunction"];
    bessel_y: "bessel_second_kind(x, order=1/3)", "x" => ["BesselSecondKind"];
    real_phase: "phase(t)", "t" => ["PhaseRealPath"];
    piecewise: "Piecewise((log(x), y > 0), otherwise=x**2)", "x" => ["Piecewise", "LogSlitPlane", "NaturalPower"];
}

#[test]
fn declared_partials_are_reordered_only_when_needed() {
    with_ctx(|ctx| {
        function(ctx, "f", Some(2), "ℂ");
        cites(ctx, "f(x, x)", "x", &["Application", "Coordinate"])?;
        cites(
            ctx,
            "∂₂f(x, y)",
            "x",
            &["Application", "Coordinate", "PartialsPerm"],
        )
    });
}

#[test]
fn second_kind_bessel_orders_outside_the_connection_formula_cite_no_rule() {
    with_ctx(|ctx| {
        // sin(πν) = 0, or sin(π(ν + 1/2)) = 0, or not known to be nonzero.
        for input in [
            "bessel_second_kind(x, order=0)",
            "modified_bessel_second_kind(x, order=2)",
            "bessel_second_kind(x, order=n)",
            "spherical_bessel_second_kind(x, order=1/2)",
        ] {
            cites(ctx, input, "x", &[])?;
        }
        cites(
            ctx,
            "spherical_bessel_second_kind(x, order=3)",
            "x",
            &["SphericalBesselSecondKind"],
        )
    });
}

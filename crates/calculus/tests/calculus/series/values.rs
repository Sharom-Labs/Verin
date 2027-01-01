//! The series value: printing, and the questions it answers.

use crate::engine::*;

use super::series;
use crate::support::{parse, text, with_ctx};

fn both(ctx: &Ctx<'_>, input: &str, up_to: &str) -> Expr {
    series(ctx, input, "0", up_to, SeriesExpansionSide::Both).unwrap()
}

#[test]
fn prints_most_significant_term_first() {
    with_ctx(|ctx| {
        let s = both(ctx, "exp(x)", "3");
        assert_eq!(text(ctx, s), "1 + x + x²/2 + x³/6 + O(x⁴)");
        let s = both(ctx, "1/sin(x)", "1");
        assert_eq!(text(ctx, s), "1/x + x/6 + O(x²)");
        let s = series(ctx, "exp(x)", "1", "1", SeriesExpansionSide::Both).unwrap();
        assert_eq!(text(ctx, s), "ℯ + ℯ·(x - 1) + O((x - 1)²)");
        Ok(())
    });
}

#[test]
fn one_sided_expansions_name_their_side() {
    with_ctx(|ctx| {
        let s = series(ctx, "sqrt(x + x^2)", "0", "3/2", SeriesExpansionSide::Right).unwrap();
        assert_eq!(text(ctx, s), "√x + x^(3/2)/2 + O(x², x → 0⁺)");
        Ok(())
    });
}

#[test]
fn answers_its_questions() {
    with_ctx(|ctx| {
        let s = both(ctx, "exp(x)", "3");
        let up_to = ctx.up_to(s, UpToOptions::default())?;
        assert_eq!(text(ctx, up_to), "3");
        let big_o = ctx.big_o(s, BigOOptions::default())?;
        assert_eq!(text(ctx, big_o), "O(x⁴)");
        let half = ctx.coefficient_of(s, parse(ctx, "x^2"), CoefficientOfOptions::default())?;
        assert_eq!(text(ctx, half), "1/2");
        let constant = ctx.coefficient_of(s, parse(ctx, "1"), CoefficientOfOptions::default())?;
        assert_eq!(text(ctx, constant), "1");
        let beyond = ctx.coefficient_of(s, parse(ctx, "x^4"), CoefficientOfOptions::default());
        assert!(matches!(
            beyond,
            Err(Error {
                kind: ErrorKind::InvalidArgument { .. },
                ..
            })
        ));
        Ok(())
    });
}

#[test]
fn an_order_is_required() {
    with_ctx(|ctx| {
        let options = SeriesExpansionOptions::default();
        let result = ctx.series_expansion(parse(ctx, "exp(x)"), parse(ctx, "x"), options);
        let Err(error) = result else {
            panic!("an expansion without up_to must raise")
        };
        assert!(
            matches!(&error.kind, ErrorKind::InvalidArgument { parameter } if parameter == "up_to")
        );
        Ok(())
    });
}

#[test]
fn equal_expansions_are_the_same_node() {
    with_ctx(|ctx| {
        let a = both(ctx, "sin(x)*cos(x)", "5");
        let b = both(ctx, "sin(2*x)/2", "5");
        assert_eq!(a, b);
        Ok(())
    });
}

#[test]
fn a_series_with_trailing_zero_terms_reads_back() {
    // The stored count of coefficients fixes the grid step: `x + O(x⁵)`
    // must store the zeros of x², x³, and x⁴.
    with_ctx(|ctx| {
        for (input, up_to, expected, big_o) in [
            ("x", "4", "x", "O(x⁵)"),
            ("x^2 + 3", "6", "x^2 + 3", "O(x⁷)"),
        ] {
            let s = series(ctx, input, "0", up_to, SeriesExpansionSide::Both)?;
            let terms = ctx.without_big_o(s, WithoutBigOOptions::default())?;
            assert_eq!(terms, parse(ctx, expected), "{input}");
            let remainder = ctx.big_o(s, BigOOptions::default())?;
            assert_eq!(text(ctx, remainder), big_o, "{input}");
        }
        Ok(())
    });
}

#[test]
fn unbounded_coefficients_agree_with_the_finite_expansion() {
    with_ctx(|ctx| {
        for (input, side, bound, power, expected) in [
            ("exp(x)", SeriesExpansionSide::Both, "5", "x^5", "1/120"),
            ("sin(x)/x^3", SeriesExpansionSide::Both, "-2", "x^-2", "1"),
            (
                "sqrt(x + x^2)",
                SeriesExpansionSide::Right,
                "3/2",
                "x^(3/2)",
                "1/2",
            ),
        ] {
            let lazy = series(ctx, input, "0", "infinity", side)?;
            let finite = series(ctx, input, "0", bound, side)?;
            let power = parse(ctx, power);
            let coefficient = ctx.coefficient_of(lazy, power, Default::default())?;
            assert_eq!(coefficient, parse(ctx, expected));
            assert_eq!(
                coefficient,
                ctx.coefficient_of(finite, power, Default::default())?
            );
            assert_eq!(ctx.up_to(lazy, Default::default())?, parse(ctx, "infinity"));
            assert!(ctx.force(lazy).unwrap_err().message.contains("up_to"));
        }
        Ok(())
    });
}

#[test]
fn a_warm_lazy_prefix_still_has_a_finite_certificate_when_recorded() {
    with_ctx(|ctx| {
        let lazy = both(ctx, "1/(1-x)", "infinity");
        let finite = both(ctx, "1/(1-x)", "1");
        let x = parse(ctx, "x");
        let warm = ctx.coefficient_of(lazy, x, Default::default())?;
        let (coefficient, recording) =
            verin_checking::record(ctx, |ctx| ctx.coefficient_of(lazy, x, Default::default()));
        assert_eq!(coefficient?, warm);
        let (_, evidence) = recording.certify(ctx, finite)?;
        assert_eq!(evidence, EvidenceLevel::VerinProved);
        Ok(())
    });
}

#[test]
fn multiplication_rejects_an_unrepresentable_logarithmic_remainder() {
    with_ctx(|ctx| {
        let s = parse(ctx, "truncated_series(x, 0, 1, 1, 1, 2147483648)");
        let error = ctx.series_multiply(s, s, Default::default()).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::PrecisionNotReached));
        Ok(())
    });
}

/// The storage is dense: exponents too large or too far apart are refused,
/// not allocated or wrapped around.
#[test]
fn exponents_beyond_the_grid_are_refused() {
    with_ctx(|ctx| {
        for input in [
            "x + x^(1/1000000000000)",
            "(x^2 + x^3)^4611686018427387904",
            "sin(x)^(-1000000000)",
        ] {
            let error = series(ctx, input, "0", "1", SeriesExpansionSide::Right).unwrap_err();
            assert!(
                matches!(error.kind, ErrorKind::PrecisionNotReached),
                "{input}"
            );
        }
        Ok(())
    });
}

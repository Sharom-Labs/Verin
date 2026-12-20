//! Public typed Rust examples and properties over the full registry.

use verin::*;

use crate::support::with_ctx;

fn text(ctx: &Ctx<'_>, e: Expr, form: ToTextForm) -> Result<String, Error> {
    ctx.to_text(
        e,
        ToTextOptions {
            form: Some(form),
            ..Default::default()
        },
    )
}

#[test]
fn a_pretty_fraction_and_its_one_line_round_trip() {
    with_ctx(|ctx| {
        // See docs/design/printing-and-parsing.md, "Examples by binding".
        let e = ctx.parse("x/2", ParseOptions::default())?;
        let line = ctx.to_text(e, ToTextOptions::default())?;
        assert_eq!(ctx.parse(&line, ParseOptions::default())?, e);
        let options = ToTextOptions {
            form: Some(ToTextForm::Pretty),
            ..Default::default()
        };
        assert_eq!(ctx.to_text(e, options)?, "x\n─\n2");
        Ok(())
    });
}

#[test]
fn layout_retains_both_fraction_operands_including_unicode_names() {
    with_ctx(|ctx| {
        // Read the operands independently back from above/below the rule.
        // Coefficients, powers, and denominator grouping all vary.
        for numerator in ["alpha_1 + 4", "7*x", "x - 13"] {
            for denominator in ["5", "gamma_2 + 12"] {
                let source = format!("({numerator})/({denominator})");
                let e = ctx.parse(&source, ParseOptions::default())?;
                let line = ctx.to_text(e, ToTextOptions::default())?;
                let recovered = ctx.parse(&line, ParseOptions::default())?;
                assert_eq!(recovered, e, "{line}");
                let pretty = text(ctx, e, ToTextForm::Pretty)?;
                assert_eq!(pretty, text(ctx, recovered, ToTextForm::Pretty)?);
                let rows: Vec<_> = pretty.lines().collect();
                assert_eq!(rows.len(), 3, "{pretty}");
                assert!(rows[1].chars().all(|c| c == '─'), "{pretty}");
                let fraction = format!("({})/({})", rows[0].trim(), rows[2].trim());
                assert_eq!(
                    ctx.parse(&fraction, ParseOptions::default())?,
                    e,
                    "{pretty}"
                );
            }
        }
        Ok(())
    });
}

#[test]
fn latex_uses_the_open_and_closed_ends_and_both_rectangle_components() {
    with_ctx(|ctx| {
        let e = ctx.parse(
            "ComplexInterval(Interval(-infinity,3,true,false),Interval(5,7,false,true))",
            ParseOptions::default(),
        )?;
        assert_eq!(
            text(ctx, e, ToTextForm::Latex)?,
            r"\left(\left(-\infty, 3\right] + i\,\left[5, 7\right)\right)"
        );
        Ok(())
    });
}

#[test]
fn latex_writes_union_operands_as_sets() {
    with_ctx(|ctx| {
        let e = ctx.parse(
            "union(FiniteSet(1,2),Interval(3,4,false,false))",
            ParseOptions::default(),
        )?;
        assert_eq!(
            text(ctx, e, ToTextForm::Latex)?,
            r"\left\{1, 2\right\} \cup \left[3, 4\right]"
        );
        Ok(())
    });
}

#[test]
fn a_typed_point_angle_round_trips_with_coordinate_labels() {
    with_ctx(|ctx| {
        let x = crate::support::integer(ctx, 1)?;
        let y = crate::support::integer(ctx, 2)?;
        let value = ctx.arctan_xy(x, y, Default::default())?;
        let printed = text(ctx, value, ToTextForm::Pretty)?;
        assert_eq!(printed, "arctan(x=1, y=2)");
        assert_eq!(ctx.parse(&printed, Default::default())?, value);
        Ok(())
    });
}

#[test]
fn numbers_have_a_binary64_display_and_an_exact_code_form() {
    with_ctx(|ctx| {
        let x = ctx.parse(
            "Float(3602879701896397/36028797018963968, bits=53)",
            Default::default(),
        )?;
        assert_eq!(ctx.to_text(x, Default::default())?, "0.1");
        let code = text(ctx, x, ToTextForm::Code)?;
        assert_eq!(
            code,
            "Float(Rational(3602879701896397, 36028797018963968), bits=53)"
        );
        let pi = ctx.parse("pi", Default::default())?;
        let options = NumericOptions {
            bits: Some(Integer::from_i64(4)),
            ..Default::default()
        };
        let approximation = ctx.numeric(pi, options)?;
        assert_eq!(
            ctx.to_text(approximation, Default::default())?,
            "3.141592653589793…"
        );
        Ok(())
    });
}

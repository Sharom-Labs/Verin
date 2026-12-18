//! `∞`, `-∞`, and `complex_infinity` in every form.

use verin_kernel::*;

use crate::support::*;

#[test]
fn infinities_in_every_form() {
    with_ctx(|ctx| {
        let infinity = call(ctx, BuiltinFunction::Infinity, &[]);
        let negative = call(ctx, BuiltinFunction::NegativeInfinity, &[]);
        let complex = call(ctx, BuiltinFunction::ComplexInfinity, &[]);
        let x = symbol(ctx, "x");
        let half = fraction(ctx, 1, 2);
        let cases = [
            (infinity, "∞", "\\infty", "infinity"),
            (negative, "-∞", "-\\infty", "-infinity"),
            (
                complex,
                "complex_infinity",
                "\\tilde{\\infty}",
                "complex_infinity",
            ),
            (
                add(ctx, &[x, infinity]),
                "x + ∞",
                "x + \\infty",
                "x + infinity",
            ),
            (
                add(ctx, &[x, negative]),
                "x - ∞",
                "x - \\infty",
                "x - infinity",
            ),
            (
                multiply(ctx, &[x, negative]),
                "x·(-∞)",
                "x \\left(-\\infty\\right)",
                "x*-infinity",
            ),
            (
                power(ctx, negative, half),
                "√(-∞)",
                "\\sqrt{-\\infty}",
                "(-infinity)**Rational(1, 2)",
            ),
            (
                power(ctx, x, negative),
                "x^(-∞)",
                "x^{-\\infty}",
                "x**(-infinity)",
            ),
        ];
        for (e, one_line, tex, python) in cases {
            let actual = (line(ctx, e), latex(ctx, e), code(ctx, e));
            assert_eq!(
                (actual.0.as_str(), actual.1.as_str(), actual.2.as_str()),
                (one_line, tex, python)
            );
        }
        Ok(())
    })
}

use cedar_kernel::*;

use crate::support::*;

#[test]
fn fractions_roots_and_powers() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let two = integer(ctx, 2);
        let square = power(ctx, x, two);
        assert_eq!(latex(ctx, square), "x^{2}");
        let term = multiply(ctx, &[pi(ctx), sqrt(ctx, two)]);
        let e = add(ctx, &[fraction(ctx, 1, 2), term, square]);
        assert_eq!(latex(ctx, e), "x^{2} + \\pi \\sqrt{2} + \\frac{1}{2}");
        let quotient = divide(ctx, x, multiply(ctx, &[two, y]));
        assert_eq!(latex(ctx, quotient), "\\frac{x}{2 y}");
        assert_eq!(
            latex(ctx, add(ctx, &[x, negate(ctx, quotient)])),
            "x - \\frac{x}{2 y}"
        );
        let one = integer(ctx, 1);
        assert_eq!(
            latex(ctx, divide(ctx, one, add(ctx, &[x, one]))),
            "\\frac{1}{x + 1}"
        );
        assert_eq!(
            latex(ctx, power(ctx, x, fraction(ctx, 1, 3))),
            "\\sqrt[3]{x}"
        );
        assert_eq!(
            latex(ctx, power(ctx, add(ctx, &[x, one]), y)),
            "\\left(x + 1\\right)^{y}"
        );
        assert_eq!(
            latex(ctx, multiply(ctx, &[two, power(ctx, integer(ctx, 3), x)])),
            "2 \\cdot 3^{x}"
        );
        assert_eq!(latex(ctx, sin(ctx, x)), "\\sin\\left(x\\right)");
        Ok(())
    });
}

#[test]
fn names_decorations_and_guards() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        assert_eq!(latex(ctx, symbol(ctx, "alpha_1")), "\\alpha_{1}");
        assert_eq!(latex(ctx, symbol(ctx, "x_max")), "x_{\\mathrm{max}}");
        assert_eq!(latex(ctx, symbol(ctx, "speed")), "\\mathit{speed}");
        assert_eq!(latex(ctx, decorated(ctx, "x", hat())), "\\hat{x}");
        let underlined = Decorations {
            under: vec![Mark::Line, Mark::Line],
            ..Decorations::default()
        };
        assert_eq!(
            latex(ctx, decorated(ctx, "A", underlined)),
            "\\underline{\\underline{A}}"
        );
        let carbon = Decorations {
            left_superscript: Some("14".into()),
            left_subscript: Some("6".into()),
            ..Decorations::default()
        };
        assert_eq!(latex(ctx, decorated(ctx, "C", carbon)), "{}^{14}_{6}C");
        assert_eq!(
            latex(ctx, divide(ctx, x, x)),
            "1 \\quad \\left(x \\neq 0\\right)"
        );
        let reals = named(ctx, "Reals", &[]);
        let element = call(ctx, BuiltinFunction::Element, &[x, reals]);
        assert_eq!(latex(ctx, element), "x \\in \\mathbb{R}");
        Ok(())
    });
}

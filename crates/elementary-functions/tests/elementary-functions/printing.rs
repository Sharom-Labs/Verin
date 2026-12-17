//! One-line and LaTeX forms of the inverse trigonometric and hyperbolic
//! functions, and the one-line round trip through the parser.

use super::*;

fn latex(ctx: &Ctx<'_>, e: Expr) -> String {
    let mut out = String::new();
    cedar_printing::write_text(ctx, e, cedar_printing::Form::Latex, &mut out).unwrap();
    out
}

#[test]
fn print_and_parse_back() {
    with_ctx(|ctx| {
        for (text, one_line, typeset) in [
            ("arcsin(x)", "arcsin(x)", "\\arcsin\\left(x\\right)"),
            ("arccos(x)", "arccos(x)", "\\arccos\\left(x\\right)"),
            ("arctan(x)", "arctan(x)", "\\arctan\\left(x\\right)"),
            ("sinh(x)", "sinh(x)", "\\sinh\\left(x\\right)"),
            ("cosh(x)", "cosh(x)", "\\cosh\\left(x\\right)"),
            ("tanh(x)", "tanh(x)", "\\tanh\\left(x\\right)"),
            (
                "arsinh(x)",
                "arsinh(x)",
                "\\operatorname{arsinh}\\left(x\\right)",
            ),
            (
                "arcosh(x)",
                "arcosh(x)",
                "\\operatorname{arcosh}\\left(x\\right)",
            ),
            (
                "artanh(x)",
                "artanh(x)",
                "\\operatorname{artanh}\\left(x\\right)",
            ),
            (
                "arctan2(y, x)",
                "arctan2(y, x)",
                "\\operatorname{arctan2}\\left(y, x\\right)",
            ),
        ] {
            let e = parse(ctx, text);
            assert_eq!(line(ctx, e), one_line, "{text}");
            assert_eq!(latex(ctx, e), typeset, "{text}");
            assert_eq!(parse(ctx, &line(ctx, e)), e, "{text}");
        }
        Ok(())
    })
}

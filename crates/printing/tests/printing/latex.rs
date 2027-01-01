use verin_kernel::*;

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
        // Too large to write out, so it stays a power: 5·2^20000, not 52^20000.
        let small = power(ctx, two, integer(ctx, -20_000));
        assert_eq!(
            latex(ctx, multiply(ctx, &[x, fraction(ctx, 1, 5), small])),
            "\\frac{x}{5 \\cdot 2^{20000}}"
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

#[test]
fn matrices_print_as_pmatrix() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let (one, two) = (integer(ctx, 1), integer(ctx, 2));
        let square = power(ctx, x, two);
        let first = call(ctx, BuiltinFunction::Tuple, &[one, x]);
        let second = call(ctx, BuiltinFunction::Tuple, &[x, square]);
        let m = named(ctx, "matrix", &[first, second]);
        assert_eq!(
            latex(ctx, m),
            "\\begin{pmatrix} 1 & x \\\\ x & x^{2} \\end{pmatrix}"
        );
        // A column, and rows of unequal length (not a matrix: a call).
        let column = named(
            ctx,
            "matrix",
            &[
                call(ctx, BuiltinFunction::Tuple, &[one]),
                call(ctx, BuiltinFunction::Tuple, &[x]),
            ],
        );
        assert_eq!(
            latex(ctx, column),
            "\\begin{pmatrix} 1 \\\\ x \\end{pmatrix}"
        );
        let ragged = named(
            ctx,
            "matrix",
            &[first, call(ctx, BuiltinFunction::Tuple, &[x])],
        );
        assert!(
            latex(ctx, ragged).starts_with("\\operatorname{matrix}"),
            "{}",
            latex(ctx, ragged)
        );
        Ok(())
    });
}

#[test]
fn a_head_without_conventional_notation_prints_as_an_escaped_operator() -> Result<(), Error> {
    use std::sync::Arc;
    use verin_api::{PrintingOperations, ToTextForm, ToTextOptions};
    use verin_execution::Run;

    let test = verin_test_support::start();
    let mut builder = RegistryBuilder::new();
    verin_printing::register_standard(&mut builder).unwrap();
    let head = builder
        .function(function("unknown_head", Some(0), Decorations::default()))
        .unwrap();
    let workspace = Workspace::new(Arc::new(
        builder.finish(verin_printing::OPERATIONS).unwrap(),
    ));
    test.track_engine_memory(workspace.engine_memory());
    workspace.run(Arc::new(Settings::default()), &Run::unlimited(), |ctx| {
        let e = ctx.construct(head, &[])?;
        assert_eq!(
            ctx.to_text(
                e,
                ToTextOptions {
                    form: Some(ToTextForm::Latex),
                    ..Default::default()
                },
            )?,
            r"\operatorname{unknown\_head}",
        );
        Ok::<_, Error>(())
    })?;
    drop(workspace);
    test.finish();
    Ok(())
}

#[test]
fn arctangent_coordinates_preserve_both_arguments() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        let inner = named(ctx, "arctan_xy", &[x, y]);
        let inner_text = r"\arctan\left(x=x, y=y\right)";
        assert_eq!(latex(ctx, inner), inner_text);
        let outer = named(ctx, "arctan_xy", &[inner, inner]);
        assert_eq!(
            latex(ctx, outer),
            format!(r"\arctan\left(x={inner_text}, y={inner_text}\right)")
        );
        Ok(())
    });
}

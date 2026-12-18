use super::*;

#[test]
fn numbers_and_gaussian_rationals() {
    with_ctx(|ctx| {
        assert_eq!(abs(ctx, int(ctx, -3)), int(ctx, 3));
        assert_eq!(abs(ctx, fraction(ctx, -1, 2)), fraction(ctx, 1, 2));
        assert_eq!(abs(ctx, gaussian(ctx, 3, 4)), int(ctx, 5));
        assert_eq!(abs(ctx, gaussian(ctx, 1, 1)), sqrt(ctx, int(ctx, 2)));
        assert_eq!(abs(ctx, gaussian(ctx, 0, -2)), int(ctx, 2));
        assert_eq!(abs(ctx, i(ctx)), int(ctx, 1));
        // |2 + 2ⅈ| = 2√2, in canonical radical form.
        let two_root_two = ctx.multiply(int(ctx, 2), sqrt(ctx, int(ctx, 2)))?;
        assert_eq!(abs(ctx, gaussian(ctx, 2, 2)), two_root_two);
        Ok(())
    })
}

#[test]
fn constants_and_signs_from_facts() {
    with_ctx(|ctx| {
        assert_eq!(abs(ctx, pi(ctx)), pi(ctx));
        let p = member(ctx, "p", "PositiveReals");
        let n = member(ctx, "n", "NegativeReals");
        assert_eq!(abs(ctx, p), p);
        assert_eq!(abs(ctx, n), negate(ctx, n));
        let r = member(ctx, "r", "Reals");
        assert_eq!(
            abs(ctx, ctx.power(r, int(ctx, 2))?),
            ctx.power(r, int(ctx, 2))?
        );
        assert!(is_call(ctx, abs(ctx, r), "abs"));
        Ok(())
    })
}

#[test]
fn products_powers_and_idempotence() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        let product = ctx.multiply(int(ctx, -3), ctx.multiply(x, y)?)?;
        let expected = ctx.construct_builtin(
            BuiltinFunction::Multiply,
            &[int(ctx, 3), abs(ctx, x), abs(ctx, y)],
        )?;
        assert_eq!(abs(ctx, product), expected);
        let cube = ctx.power(x, int(ctx, 3))?;
        assert_eq!(abs(ctx, cube), ctx.power(abs(ctx, x), int(ctx, 3))?);
        let inverse = ctx.power(x, int(ctx, -1))?;
        assert_eq!(abs(ctx, inverse), ctx.power(abs(ctx, x), int(ctx, -1))?);
        assert_eq!(abs(ctx, abs(ctx, x)), abs(ctx, x));
        assert_eq!(abs(ctx, conjugate(ctx, x)), abs(ctx, x));
        assert_eq!(abs(ctx, ctx.multiply(i(ctx), x)?), abs(ctx, x));
        // A complex exponent keeps the call.
        let complex = ctx.power(x, y)?;
        assert!(is_call(ctx, abs(ctx, complex), "abs"));
        Ok(())
    })
}

#[test]
fn evenness_and_exponentials() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        let difference = ctx.add(x, negate(ctx, y))?;
        let reversed = ctx.add(y, negate(ctx, x))?;
        assert_eq!(abs(ctx, difference), abs(ctx, reversed));
        assert_eq!(abs(ctx, negate(ctx, x)), abs(ctx, x));
        let exponential = call(ctx, BuiltinFunction::Exp, x)?;
        let expected = call(ctx, BuiltinFunction::Exp, real_part(ctx, x))?;
        assert_eq!(abs(ctx, exponential), expected);
        Ok(())
    })
}

#[test]
fn sign_of_a_nonzero_value_keeps_its_definedness() {
    with_ctx(|ctx| {
        let z = symbol(ctx, "z");
        let h = symbol(ctx, "h");
        // exp is never zero, so |sign(exp z)| is 1.
        let exponential = call(ctx, BuiltinFunction::Exp, z)?;
        assert_eq!(abs(ctx, sign(ctx, exponential)), int(ctx, 1));
        // Dropping exp(1/h) keeps h ≠ 0.
        let reciprocal = call(ctx, BuiltinFunction::Exp, ctx.power(h, int(ctx, -1))?)?;
        let expected = guarded(ctx, int(ctx, 1), &[not_equal_zero(ctx, h)]);
        assert_eq!(abs(ctx, sign(ctx, reciprocal)), expected);
        assert!(is_call(ctx, abs(ctx, sign(ctx, z)), "abs"));
        Ok(())
    })
}

#[test]
fn printing_and_parsing() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        let e = ctx.add(abs(ctx, ctx.add(x, y)?), int(ctx, 1))?;
        assert_eq!(line(ctx, e), "|x + y| + 1");
        assert_eq!(parse(ctx, &line(ctx, e)), e);
        let nested = abs(ctx, ctx.add(abs(ctx, x), negate(ctx, y))?);
        assert_eq!(parse(ctx, &line(ctx, nested)), nested);
        assert_eq!(parse(ctx, "abs(x)"), abs(ctx, x));
        Ok(())
    })
}

#[test]
fn latex_and_code_forms() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let form = |e: Expr, form: verin_printing::Form| {
            let mut out = String::new();
            verin_printing::write_text(ctx, e, form, &mut out).unwrap();
            out
        };
        use verin_printing::Form::{Code, Latex, OneLine};
        let cases = [
            (abs(ctx, x), "\\left|x\\right|", "abs(x)", "|x|"),
            (
                conjugate(ctx, x),
                "\\overline{x}",
                "x.conjugate()",
                "conjugate(x)",
            ),
            (
                apply(ctx, "real_part", x)?,
                "\\operatorname{Re}\\left(x\\right)",
                "x.real_part()",
                "real_part(x)",
            ),
            (
                apply(ctx, "imaginary_part", x)?,
                "\\operatorname{Im}\\left(x\\right)",
                "x.imaginary_part()",
                "imaginary_part(x)",
            ),
            (
                sign(ctx, x),
                "\\operatorname{sgn}\\left(x\\right)",
                "x.sign()",
                "sign(x)",
            ),
            (
                apply(ctx, "phase", x)?,
                "\\arg\\left(x\\right)",
                "x.phase()",
                "phase(x)",
            ),
        ];
        for (e, latex, code, one_line) in cases {
            assert_eq!(form(e, Latex), latex);
            assert_eq!(form(e, Code), code);
            assert_eq!(form(e, OneLine), one_line);
            assert_eq!(parse(ctx, one_line), e);
        }
        Ok(())
    })
}

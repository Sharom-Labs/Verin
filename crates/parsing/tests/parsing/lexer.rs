use verin_kernel::*;

use crate::support::*;

fn decorated(ctx: &Ctx<'_>, name: &str, decorations: Decorations) -> Expr {
    ctx.symbol(
        name,
        SymbolOptions {
            decorations,
            domain: None,
        },
    )
    .unwrap()
}

#[test]
fn greek_letters_and_subscripts_spell_names() {
    with_ctx(|ctx| {
        assert_eq!(parse(ctx, "α"), symbol(ctx, "alpha"));
        assert_eq!(parse(ctx, "Ω"), symbol(ctx, "Omega"));
        assert_eq!(parse(ctx, "x₁"), symbol(ctx, "x_1"));
        assert_eq!(parse(ctx, "x_1"), symbol(ctx, "x_1"));
        assert_eq!(parse(ctx, "α₁₂"), symbol(ctx, "alpha_12"));
        assert_eq!(parse(ctx, "αβ"), symbol(ctx, "αβ"));
        assert_eq!(parse(ctx, "speed2"), symbol(ctx, "speed2"));
        Ok(())
    });
}

#[test]
fn combining_marks_scripts_and_primes_are_decorations() {
    with_ctx(|ctx| {
        let hat = Decorations {
            over: vec![Mark::Hat],
            ..Decorations::default()
        };
        assert_eq!(parse(ctx, "x\u{302}"), decorated(ctx, "x", hat));
        let stacked = Decorations {
            over: vec![Mark::Dot],
            under: vec![Mark::Line, Mark::Line],
            ..Decorations::default()
        };
        assert_eq!(
            parse(ctx, "θ\u{307}\u{332}\u{332}₁"),
            decorated(ctx, "theta_1", stacked)
        );
        let carbon = Decorations {
            left_superscript: Some("14".into()),
            left_subscript: Some("6".into()),
            ..Decorations::default()
        };
        assert_eq!(parse(ctx, "¹⁴₆C"), decorated(ctx, "C", carbon.clone()));
        let product = multiply(ctx, &[integer(ctx, 2), decorated(ctx, "C", carbon)]);
        assert_eq!(parse(ctx, "2·¹⁴₆C"), product);
        let primed = Decorations {
            primes: 2,
            ..Decorations::default()
        };
        assert_eq!(parse(ctx, "x″"), decorated(ctx, "x", primed.clone()));
        assert_eq!(parse(ctx, "x''"), decorated(ctx, "x", primed.clone()));
        assert_eq!(parse(ctx, "x′′"), decorated(ctx, "x", primed));
        Ok(())
    });
}

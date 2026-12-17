use crate::engine::*;

use crate::support::*;

#[test]
fn characteristic_polynomials_follow_mathlib() {
    with_ctx(|ctx| {
        let x = parse(ctx, "x");
        let a = integers(ctx, &[&[1, 2], &[3, 4]]);
        let options = CharacteristicPolynomialOptions::default;
        assert_eq!(
            text(ctx, ctx.characteristic_polynomial(a, x, options())?),
            "x² - 5·x - 2"
        );
        let s = matrix(ctx, &[&["a", "b"], &["c", "d"]]);
        assert_eq!(
            text(ctx, ctx.characteristic_polynomial(s, x, options())?),
            "-a·x - b·c - d·x + a·d + x²"
        );
        Ok(())
    });
}

use crate::support::*;

#[test]
fn numeric_matrices_decide_nilpotency() {
    with_ctx(|ctx| {
        let strict = integers(ctx, &[&[0, 1, 2], &[0, 0, 3], &[0, 0, 0]]);
        assert_eq!(text(ctx, is_nilpotent(ctx, strict)?), "true");
        // Nilpotent without being triangular: [[2, 4], [-1, -2]]² = 0.
        let hidden = integers(ctx, &[&[2, 4], &[-1, -2]]);
        assert_eq!(text(ctx, is_nilpotent(ctx, hidden)?), "true");
        let identity = integers(ctx, &[&[1, 0], &[0, 1]]);
        assert_eq!(text(ctx, is_nilpotent(ctx, identity)?), "false");
        Ok(())
    });
}

#[test]
fn symbolic_matrices_give_the_vanishing_coefficients() {
    with_ctx(|ctx| {
        let s = matrix(ctx, &[&["a", "1"], &["0", "a"]]);
        assert_eq!(text(ctx, is_nilpotent(ctx, s)?), "a = 0");
        // Over ℚ[x], coefficients without a common root decide it.
        let apart = matrix(ctx, &[&["x", "1"], &["0", "x + 1"]]);
        assert_eq!(text(ctx, is_nilpotent(ctx, apart)?), "false");
        // So does a nonzero constant coefficient.
        let shifted = matrix(ctx, &[&["x", "1"], &["-x", "1 - x"]]);
        assert_eq!(text(ctx, is_nilpotent(ctx, shifted)?), "false");
        let symbolic_nilpotent = matrix(ctx, &[&["x", "-x"], &["x", "-x"]]);
        assert_eq!(text(ctx, is_nilpotent(ctx, symbolic_nilpotent)?), "true");
        let outside = matrix(ctx, &[&["sin(x)", "1"], &["0", "0"]]);
        assert_eq!(text(ctx, is_nilpotent(ctx, outside)?), "sin(x) = 0");
        Ok(())
    });
}

//! Properties every form shares: output depends only on structure.

use crate::support::*;

#[test]
fn the_same_expression_prints_the_same_whatever_the_build_order() {
    with_ctx(|ctx| {
        let names = ["x", "y", "z"].map(|name| symbol(ctx, name));
        let mut generator = 0x5eed_u64;
        for _ in 0..16 {
            let mut terms = Vec::new();
            for _ in 0..4 {
                generator = generator
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                let variable = names[(generator >> 33) as usize % 3];
                let exponent = integer(ctx, ((generator >> 40) % 4) as i64 + 1);
                terms.push(power(ctx, variable, exponent));
            }
            let forward = add(ctx, &terms);
            terms.reverse();
            let backward = add(ctx, &terms);
            assert_eq!(line(ctx, forward), line(ctx, backward));
            assert_eq!(code(ctx, forward), code(ctx, backward));
        }
        Ok(())
    });
}

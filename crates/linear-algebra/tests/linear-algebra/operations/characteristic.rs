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

#[test]
#[ignore = "slow: checks the dense rational polynomial against separate determinants"]
fn dense_rational_characteristic_polynomial_agrees_with_shifted_determinants() {
    with_ctx(|ctx| {
        // Different row scales, including a denominator that vanishes in
        // the largest word-prime image. The odd order checks the sign too.
        let shifts = [
            2,
            3,
            5,
            7,
            11,
            13,
            17,
            19,
            23,
            29,
            31,
            37,
            41,
            43,
            47,
            53,
            2_147_483_647_i64,
        ];
        let n = shifts.len();
        let rows: Vec<Vec<Expr>> = (0..n)
            .map(|i| {
                (0..n)
                    .map(|j| {
                        let a = ((i * i + 2 * j * j + i * j + 3) % 13) as i64 - 6;
                        parse(ctx, &format!("{a}/{}", shifts[i]))
                    })
                    .collect()
            })
            .collect();
        let a = ctx.matrix(&rows, MatrixOptions::default())?;
        let x = parse(ctx, "x");
        let p = ctx.characteristic_polynomial(a, x, CharacteristicPolynomialOptions::default())?;
        let minus_one = ctx.integer(Integer::from_i64(-1))?;
        for k in [0, 2, -3] {
            let value = ctx.integer(Integer::from_i64(k))?;
            let shifted: Vec<Vec<Expr>> = rows
                .iter()
                .enumerate()
                .map(|(i, row)| {
                    row.iter()
                        .enumerate()
                        .map(|(j, &a)| {
                            if i == j {
                                ctx.add(value, ctx.multiply(minus_one, a)?)
                            } else {
                                ctx.multiply(minus_one, a)
                            }
                        })
                        .collect::<Result<_, _>>()
                })
                .collect::<Result<_, _>>()?;
            let shifted = ctx.matrix(&shifted, MatrixOptions::default())?;
            let evaluated = ctx.force(ctx.substitute_exact(
                p,
                &[(x, value)],
                SubstituteExactOptions::default(),
            )?)?;
            assert_eq!(evaluated, determinant(ctx, shifted)?);
        }
        Ok(())
    });
}

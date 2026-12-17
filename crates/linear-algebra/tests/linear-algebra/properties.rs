//! Property tests over pseudo-random matrices (deterministic seeds).

use cedar::*;

use crate::support::*;

/// A small deterministic generator (xorshift).
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn small(&mut self) -> i64 {
        (self.next() % 9) as i64 - 4
    }

    fn integers(&mut self, ctx: &Ctx<'_>, rows: usize, columns: usize) -> Expr {
        let entries: Vec<Vec<i64>> = (0..rows)
            .map(|_| (0..columns).map(|_| self.small()).collect())
            .collect();
        let rows: Vec<&[i64]> = entries.iter().map(Vec::as_slice).collect();
        integers(ctx, &rows)
    }
}

fn identity(ctx: &Ctx<'_>, size: usize) -> Expr {
    ctx.identity_matrix(
        &Integer::from_i64(size as i64),
        IdentityMatrixOptions::default(),
    )
    .unwrap()
}

#[test]
#[ignore = "slow: property test over many random matrices"]
fn determinants_multiply() {
    let mut random = Random(0x5eed_0001);
    with_plain_ctx(|ctx| {
        for size in 1..6 {
            for _ in 0..10 {
                let a = random.integers(ctx, size, size);
                let b = random.integers(ctx, size, size);
                let together = determinant(ctx, product(ctx, a, b)?)?;
                let apart = ctx.multiply(determinant(ctx, a)?, determinant(ctx, b)?)?;
                assert_eq!(together, apart);
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: property test over many random matrices"]
fn inverses_multiply_to_the_identity() {
    let mut random = Random(0x5eed_0002);
    with_plain_ctx(|ctx| {
        for size in 1..6 {
            for _ in 0..10 {
                let a = random.integers(ctx, size, size);
                match inverse(ctx, a) {
                    Ok(inverse) => {
                        let product = product(ctx, a, inverse)?;
                        assert_eq!(text(ctx, product), text(ctx, identity(ctx, size)));
                    }
                    Err(error) => {
                        assert_eq!(error.kind, ErrorKind::SingularMatrix);
                        assert_eq!(text(ctx, determinant(ctx, a)?), "0");
                    }
                }
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: property test over many random matrices"]
fn rank_plus_nullity_is_the_column_count() {
    let mut random = Random(0x5eed_0003);
    with_plain_ctx(|ctx| {
        for rows in 1..5 {
            for columns in 1..5 {
                // Products of thin factors make low ranks common.
                let inner = 1 + (random.next() % 3) as usize;
                let a = product(
                    ctx,
                    random.integers(ctx, rows, inner),
                    random.integers(ctx, inner, columns),
                )?;
                let a = ctx.matrix_add(
                    a,
                    ctx.zero_matrix(
                        &Integer::from_i64(rows as i64),
                        &Integer::from_i64(columns as i64),
                        ZeroMatrixOptions::default(),
                    )?,
                    MatrixAddOptions::default(),
                )?;
                let nullity = null_space(ctx, a)?.len() as i64;
                assert_eq!(rank(ctx, a)? + nullity, columns as i64);
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: property test over many random matrices"]
fn row_reduction_is_idempotent() {
    let mut random = Random(0x5eed_0004);
    with_plain_ctx(|ctx| {
        for _ in 0..30 {
            let a = random.integers(ctx, 3, 4);
            let once = row_reduce(ctx, a)?;
            assert_eq!(row_reduce(ctx, once)?, once);
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: property test over random symbolic matrices"]
fn symbolic_inverses_check_at_points() {
    with_plain_ctx(|ctx| {
        let a = matrix(
            ctx,
            &[&["x", "1", "0"], &["2", "y", "1"], &["0", "1", "x + y"]],
        );
        let inverse = inverse(ctx, a)?;
        let checkers = ctx.registry().checkers(ctx.operation("inverse").unwrap());
        let level = checkers[0](ctx, &[Value::Expr(a)], &Value::Expr(inverse))?;
        assert_eq!(level, EvidenceLevel::NumericallyChecked);
        Ok(())
    });
}

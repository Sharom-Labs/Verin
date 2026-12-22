//! Property tests over pseudo-random matrices (deterministic seeds).

use crate::engine::*;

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

#[test]
#[ignore = "slow: property test over many random matrices"]
fn powers_add_their_exponents() {
    let mut random = Random(0x5eed_0003);
    with_plain_ctx(|ctx| {
        for size in 1..5 {
            let a = random.integers(ctx, size, size);
            for n in 0..4 {
                for m in 0..4 {
                    let apart = product(ctx, power(ctx, a, n)?, power(ctx, a, m)?)?;
                    assert_eq!(text(ctx, apart), text(ctx, power(ctx, a, n + m)?));
                }
            }
            if let Ok(inverse) = inverse(ctx, a) {
                assert_eq!(text(ctx, power(ctx, a, -1)?), text(ctx, inverse));
                let back = product(ctx, power(ctx, a, -2)?, power(ctx, a, 3)?)?;
                assert_eq!(text(ctx, back), text(ctx, a));
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: property test over many random matrices"]
fn adjugates_multiply_to_the_determinant() {
    let mut random = Random(0x5eed_0004);
    with_plain_ctx(|ctx| {
        for size in 1..6 {
            for round in 0..10 {
                // Every third matrix has rank at most n − 1 (a product through n − 1).
                let mut a = random.integers(ctx, size, size);
                if round % 3 == 0 && size > 1 {
                    let stacked = product(
                        ctx,
                        random.integers(ctx, size, size - 1),
                        random.integers(ctx, size - 1, size),
                    )?;
                    a = stacked;
                }
                let adjugate = adjugate(ctx, a)?;
                let left = product(ctx, adjugate, a)?;
                let right = product(ctx, a, adjugate)?;
                let determinant = determinant(ctx, a)?;
                let d = text(ctx, determinant);
                let expected: Vec<Vec<String>> = (0..size)
                    .map(|i| {
                        (0..size)
                            .map(|j| if i == j { d.clone() } else { "0".into() })
                            .collect()
                    })
                    .collect();
                let expected = format!(
                    "matrix({})",
                    expected
                        .iter()
                        .map(|row| if size == 1 {
                            format!("({},)", row[0])
                        } else {
                            format!("({})", row.join(", "))
                        })
                        .collect::<Vec<_>>()
                        .join(", ")
                );
                assert_eq!(text(ctx, left), expected);
                assert_eq!(text(ctx, right), expected);
                // Cofactor expansion along the first row is the determinant.
                let mut expansion = ctx.integer(Integer::ZERO)?;
                for column in 0..size {
                    let entry = ctx.entry(
                        a,
                        &Integer::ZERO,
                        &Integer::from_i64(column as i64),
                        EntryOptions::default(),
                    )?;
                    let term = ctx.multiply(entry, cofactor(ctx, a, 0, column as i64)?)?;
                    expansion = ctx.add(expansion, term)?;
                }
                assert_eq!(expansion, determinant);
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: property test over many random matrices"]
fn echelon_forms_are_row_equivalent() {
    let mut random = Random(0x5eed_0005);
    with_plain_ctx(|ctx| {
        for rows in 1..5 {
            for columns in 1..5 {
                let a = random.integers(ctx, rows, columns);
                let form = echelon_form(ctx, a)?;
                assert_eq!(
                    text(ctx, row_reduce(ctx, form)?),
                    text(ctx, row_reduce(ctx, a)?)
                );
                let rows_space = ctx.row_space(a, Default::default())?;
                let columns_space = ctx.column_space(a, Default::default())?;
                let rank = ctx.integer(Integer::from_i64(rank(ctx, a)?))?;
                for space in [rows_space, columns_space] {
                    assert_eq!(ctx.dimension(space, Default::default())?, rank);
                }
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: seeded comparisons of eager, deferred and structural matrix paths"]
fn deferred_observations_and_actions_agree_with_eager_matrices() {
    let mut random = Random(0x17682);
    with_plain_ctx(|ctx| {
        for _ in 0..20 {
            let m = integers(ctx, &[&[1, random.small()], &[0, 1]]);
            let b = random.integers(ctx, 2, 1);
            for op in [
                "inverse",
                "determinant",
                "matrix_power",
                "exp",
                "adjugate",
                "cofactor_matrix",
            ] {
                let mut args = vec![Value::Expr(m)];
                if op == "matrix_power" {
                    args.push(Value::Integer(Integer::from_i64(random.small().abs())))
                }
                let pending = deferred_call(ctx, ctx.operation(op).unwrap(), args.clone())?;
                let Value::Expr(eager) = ctx.call_named(op, &args)? else {
                    panic!()
                };
                if op != "determinant" {
                    assert_eq!(
                        ctx.shape(pending, Default::default())?,
                        ctx.shape(eager, Default::default())?
                    );
                    assert_eq!(
                        product(ctx, pending, b)?,
                        product(ctx, eager, b)?,
                        "{op}: {} * {}",
                        text(ctx, m),
                        text(ctx, b)
                    );
                }
                assert_eq!(text(ctx, pending), text(ctx, eager));
                assert_eq!(ctx.force(pending)?, eager);
            }
        }
        Ok(())
    });
}

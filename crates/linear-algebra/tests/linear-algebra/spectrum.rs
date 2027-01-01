use crate::engine::*;
use crate::support::{integers, matrix, product, with_ctx};

#[test]
fn rational_spectrum_counts_algebraic_multiplicity() {
    with_ctx(|ctx| {
        let a = matrix(
            ctx,
            &[&["-1/2", "0", "0"], &["0", "2/3", "1"], &["0", "0", "2/3"]],
        );
        let seq = ctx.eigenvalues(a, EigenvaluesOptions::default())?;
        let terms =
            ctx.sequence_prefix(seq, &Integer::from_i64(3), SequencePrefixOptions::default())?;
        assert_eq!(
            terms,
            vec![
                crate::support::parse(ctx, "-1/2"),
                crate::support::parse(ctx, "2/3"),
                crate::support::parse(ctx, "2/3")
            ]
        );
        let spaces = ctx.eigenvectors(a, EigenvectorsOptions::default())?;
        let spaces = ctx.sequence_prefix(spaces, &Integer::from_i64(3), Default::default())?;
        let two_thirds = crate::support::parse(ctx, "2/3");
        let space = spaces
            .into_iter()
            .find(|&s| ctx.eigenvalue(s, EigenvalueOptions::default()) == Ok(two_thirds))
            .unwrap();
        assert_eq!(
            ctx.algebraic_multiplicity(space, AlgebraicMultiplicityOptions::default())?,
            ctx.integer(Integer::from_i64(2))?
        );
        assert_eq!(
            ctx.dimension(space, DimensionOptions::default())?,
            ctx.integer(Integer::ONE)?
        );
        Ok(())
    });
}

#[test]
fn jordan_chains_for_repeated_nonreal_roots() {
    with_ctx(|ctx| {
        // Two coupled copies of the real rotation. Over C each eigenvalue
        // has algebraic multiplicity two but only one independent eigenvector.
        let a = integers(
            ctx,
            &[&[0, -1, 1, 0], &[1, 0, 0, 1], &[0, 0, 0, -1], &[0, 0, 1, 0]],
        );
        assert_eq!(
            ctx.is_diagonalizable(a, IsDiagonalizableOptions::default())?,
            Truth::False
        );
        assert!(matches!(
            ctx.decomposition(a, DecompositionKind::Eigen, DecompositionOptions::default()),
            Err(Error {
                kind: ErrorKind::NotDiagonalizable,
                ..
            })
        ));
        let form = ctx.decomposition(
            a,
            DecompositionKind::Jordan,
            DecompositionOptions::default(),
        )?;
        let p = ctx.jordan_p(form, JordanPOptions::default())?;
        let j = ctx.jordan_j(form, JordanJOptions::default())?;
        assert_eq!(product(ctx, a, p)?, product(ctx, p, j)?);
        assert_eq!(crate::support::rank(ctx, p)?, 4);
        for (r, c) in [(0, 1), (2, 3)] {
            assert_eq!(
                ctx.entry(
                    j,
                    &Integer::from_i64(r),
                    &Integer::from_i64(c),
                    EntryOptions::default()
                )?,
                ctx.integer(Integer::ONE)?
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: isolates three cubic embeddings and verifies each eigenvector exactly"]
fn irreducible_cubic_eigenspaces_satisfy_the_eigenvalue_equation() {
    with_ctx(|ctx| {
        // x^3 - x - 1 has one real root, two non-real roots, no rational root.
        let a = integers(ctx, &[&[0, 0, 1], &[1, 0, 1], &[0, 1, 0]]);
        assert_eq!(
            ctx.is_diagonalizable(a, IsDiagonalizableOptions::default())?,
            Truth::True
        );
        let spaces = ctx.eigenvectors(a, EigenvectorsOptions::default())?;
        let spaces = ctx.sequence_prefix(spaces, &Integer::from_i64(3), Default::default())?;
        assert_eq!(spaces.len(), 3);
        let zero = ctx.integer(Integer::ZERO)?;
        for space in spaces {
            let lambda = ctx.eigenvalue(space, EigenvalueOptions::default())?;
            let basis = ctx.basis(space, BasisOptions::default())?;
            assert_eq!(basis.len(), 1);
            let vector = basis[0];
            let lhs = product(ctx, a, vector)?;
            let left = ctx.vector_components(lhs, Default::default())?;
            let right = ctx.vector_components(vector, Default::default())?;
            for (left, right) in left.into_iter().zip(right) {
                let residue = ctx.add(
                    left,
                    ctx.multiply(
                        ctx.integer(Integer::from_i64(-1))?,
                        ctx.multiply(lambda, right)?,
                    )?,
                )?;
                assert_eq!(ctx.to_root(residue, ToRootOptions::default())?, zero);
            }
        }
        Ok(())
    });
}

#[test]
fn jordan_chains_of_different_lengths_survive_a_change_of_basis() {
    with_ctx(|ctx| {
        let j = integers(
            ctx,
            &[
                &[2, 1, 0, 0, 0, 0],
                &[0, 2, 1, 0, 0, 0],
                &[0, 0, 2, 0, 0, 0],
                &[0, 0, 0, 2, 1, 0],
                &[0, 0, 0, 0, 2, 0],
                &[0, 0, 0, 0, 0, 2],
            ],
        );
        let s = integers(
            ctx,
            &[
                &[1, 2, 0, 1, 0, 0],
                &[0, 1, 0, 0, 2, 0],
                &[0, 0, 1, 2, 0, 1],
                &[0, 0, 0, 1, 0, 0],
                &[1, 2, 0, 1, 1, 0],
                &[0, 0, 1, 2, 0, 2],
            ],
        );
        let a = product(ctx, product(ctx, s, j)?, crate::support::inverse(ctx, s)?)?;
        let result = ctx.decomposition(
            a,
            DecompositionKind::Jordan,
            DecompositionOptions::default(),
        )?;
        let p = ctx.jordan_p(result, JordanPOptions::default())?;
        let form = ctx.jordan_j(result, JordanJOptions::default())?;
        assert_eq!(form, j);
        assert_eq!(crate::support::rank(ctx, p)?, 6);
        assert_eq!(product(ctx, a, p)?, product(ctx, p, form)?);
        Ok(())
    });
}

#[test]
fn a_singular_value_can_be_an_exact_root_of_an_algebraic_number() {
    with_ctx(|ctx| {
        // The singular values are the positive roots of x^4 - 3x² + 1;
        // neither squared singular value is rational.
        let a = integers(ctx, &[&[1, 1], &[0, 1]]);
        let svd = ctx.decomposition(a, DecompositionKind::Svd, Default::default())?;
        let s = ctx.decomposition_factor(svd, "S", Default::default())?;
        // Nothing is said about constants that are proved nonzero.
        assert!(!crate::support::text(ctx, s).contains('≠'));
        let zero = ctx.integer(Integer::ZERO)?;
        let one = ctx.integer(Integer::ONE)?;
        let minus_three = ctx.integer(Integer::from_i64(-3))?;
        let mut values = Vec::new();
        for i in [Integer::ZERO, Integer::ONE] {
            let sigma = ctx.entry(s, &i, &i, Default::default())?;
            let square = ctx.multiply(sigma, sigma)?;
            let residual = ctx.add(
                ctx.add(
                    ctx.multiply(square, square)?,
                    ctx.multiply(minus_three, square)?,
                )?,
                one,
            )?;
            assert_eq!(ctx.to_root(residual, Default::default())?, zero);
            values.push(sigma);
        }
        assert!(verin_algebraic_numbers::compare_real(ctx, values[0], values[1])?.is_gt());
        assert!(verin_algebraic_numbers::compare_real(ctx, values[1], zero)?.is_gt());
        Ok(())
    });
}

#[test]
fn eigenspaces_expose_eigenvalue_collisions_and_geometric_multiplicity() {
    with_ctx(|ctx| {
        let matrix = crate::support::matrix(ctx, &[&["x", "1"], &["0", "0"]]);
        let vectors = ctx.eigenvectors(matrix, Default::default())?;
        let generic = ctx.matrix_generic(vectors, Default::default())?;
        assert_eq!(
            ctx.sequence_len(generic, Default::default())?,
            Integer::from_i64(2)
        );
        let zero = crate::support::parse(ctx, "x = 0");
        let exceptional = ctx.matrix_when(vectors, zero, Default::default())?;
        assert_eq!(
            ctx.sequence_len(exceptional, Default::default())?,
            Integer::ONE
        );
        let space = ctx.sequence_prefix(exceptional, &Integer::ONE, Default::default())?[0];
        assert_eq!(ctx.basis(space, Default::default())?.len(), 1);
        let multiplicity = ctx.algebraic_multiplicity(space, Default::default())?;
        assert_eq!(
            crate::support::text(ctx, multiplicity)
                .split_whitespace()
                .next(),
            Some("2")
        );
        Ok(())
    });
}

#[test]
fn minimal_polynomial_uses_the_largest_block_at_each_irreducible_factor() {
    use crate::support::parse;

    with_ctx(|ctx| {
        let x = parse(ctx, "x");
        let minimal = |a| ctx.minimal_polynomial(a, x, MinimalPolynomialOptions::default());
        // Same characteristic polynomial in both cases. The upper right
        // identity joins the two rotation blocks into a longer chain.
        let a = |coupling| {
            integers(
                ctx,
                &[
                    &[0, -1, coupling, 0],
                    &[1, 0, 0, coupling],
                    &[0, 0, 0, -1],
                    &[0, 0, 1, 0],
                ],
            )
        };
        assert_eq!(minimal(a(0))?, parse(ctx, "x^2 + 1"));
        assert_eq!(minimal(a(1))?, parse(ctx, "x^4 + 2*x^2 + 1"));
        assert_eq!(minimal(matrix(ctx, &[&["1/2"]]))?, parse(ctx, "x - 1/2"));
        assert_eq!(minimal(integers(ctx, &[]))?, parse(ctx, "1"));
        Ok(())
    });
}

#[test]
fn specializing_an_off_diagonal_parameter_can_lower_the_minimal_polynomial_degree() {
    use crate::support::parse;

    with_ctx(|ctx| {
        let x = parse(ctx, "x");
        let b = parse(ctx, "b");
        let a = matrix(ctx, &[&["2", "b"], &["0", "2"]]);
        let polynomial = ctx.minimal_polynomial(a, x, Default::default())?;
        for (value, expected) in [("0", "x - 2"), ("1", "x^2 - 4*x + 4")] {
            assert_eq!(
                ctx.substitute(polynomial, &[(b, parse(ctx, value))], Default::default())?,
                parse(ctx, expected),
            );
        }
        Ok(())
    });
}

#[test]
fn spectral_factor_solves_work_for_multiple_right_sides() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[4, 2], &[2, 1]]);
        let b = integers(ctx, &[&[6, 2], &[3, 1]]);
        for kind in [DecompositionKind::Svd, DecompositionKind::Polar] {
            let d = ctx.decomposition(a, kind, Default::default())?;
            let x = ctx.decomposition_solve(d, b, Default::default())?;
            let actual = ctx.force(product(ctx, a, x)?)?;
            for i in [Integer::ZERO, Integer::ONE] {
                for j in [Integer::ZERO, Integer::ONE] {
                    let entry = ctx.entry(actual, &i, &j, Default::default())?;
                    let expanded = ctx.force(ctx.expand(entry, Default::default())?)?;
                    assert_eq!(expanded, ctx.entry(b, &i, &j, Default::default())?);
                }
            }
        }
        Ok(())
    });
}

#[test]
fn a_symbolic_triangular_matrix_needs_a_basis_not_just_a_split_polynomial() {
    with_ctx(|ctx| {
        for (rows, expected) in [
            ([&["x", "0"][..], &["x", "x"][..]], Truth::Unknown),
            ([&["x", "0"][..], &["1", "x"][..]], Truth::False),
            ([&["x", "0"][..], &["1", "x + 1"][..]], Truth::True),
        ] {
            let a = matrix(ctx, &rows);
            assert_eq!(ctx.is_diagonalizable(a, Default::default())?, expected);
        }
        Ok(())
    });
}

#[test]
fn symbolic_quadratic_diagonalizability_distinguishes_root_collisions() {
    with_ctx(|ctx| {
        for (rows, expected) in [
            ([&["x", "1"][..], &["2", "x"][..]], Truth::True),
            ([&["x + 1", "1"][..], &["-1", "x - 1"][..]], Truth::False),
            ([&["x", "1"][..], &["x", "x"][..]], Truth::Unknown),
        ] {
            let a = matrix(ctx, &rows);
            assert_eq!(ctx.is_diagonalizable(a, Default::default())?, expected);
        }
        Ok(())
    });
}

#[test]
fn exact_spectrum_consumers_agree_across_precision_settings() {
    use std::sync::Arc;

    with_ctx(|ctx| {
        let a = integers(
            ctx,
            &[&[0, 2, 0, 0], &[1, 0, 0, 0], &[0, 0, 0, 3], &[0, 0, 1, 0]],
        );
        let eigenvalues = ctx.eigenvalues(a, Default::default())?;
        let count = Integer::from_i64(4);
        let values = ctx.sequence_prefix(eigenvalues, &count, Default::default())?;
        for (i, kind) in [DecompositionKind::Eigen, DecompositionKind::Jordan]
            .into_iter()
            .enumerate()
        {
            let settings = Arc::new(Settings {
                precision_bits: 128 << i,
                ..Settings::default()
            });
            ctx.with_settings(settings, |ctx| -> Result<(), Error> {
                let spaces = ctx.eigenvectors(a, Default::default())?;
                let spaces = ctx.sequence_prefix(spaces, &count, Default::default())?;
                let roots = spaces
                    .into_iter()
                    .map(|space| ctx.eigenvalue(space, Default::default()))
                    .collect::<Result<Vec<_>, _>>()?;
                assert_eq!(roots.len(), values.len());
                assert!(roots.iter().all(|root| values.contains(root)));
                let d = ctx.decomposition(a, kind, Default::default())?;
                let (basis, normal) = match kind {
                    DecompositionKind::Eigen => (
                        ctx.eigenvector_matrix(d, Default::default())?,
                        ctx.diagonal_matrix(d, Default::default())?,
                    ),
                    _ => (
                        ctx.jordan_p(d, Default::default())?,
                        ctx.jordan_j(d, Default::default())?,
                    ),
                };
                assert_eq!(product(ctx, a, basis)?, product(ctx, basis, normal)?);
                Ok(())
            })?;
        }
        Ok(())
    });
}

#[test]
fn two_symbolic_eigenvalues_have_only_collision_and_separation_cases() {
    with_ctx(|ctx| {
        let a = matrix(ctx, &[&["a", "1"], &["0", "b"]]);
        let spaces = ctx.eigenvectors(a, Default::default())?;
        let cases = ctx.matrix_cases(spaces, Default::default())?;
        let mut counts = cases
            .iter()
            .map(|&case| ctx.sequence_len(case, Default::default()))
            .collect::<Result<Vec<_>, _>>()?;
        counts.sort_unstable();
        assert_eq!(counts, [Integer::ONE, Integer::from_i64(2)]);
        Ok(())
    });
}

#[test]
fn symbolic_eigenvalues_keep_the_conditions_of_entries_they_do_not_show() {
    with_ctx(|ctx| {
        let a = matrix(ctx, &[&["1", "1/x"], &["0", "2"]]);
        let levels = ctx.eigenvalues(a, EigenvaluesOptions::default())?;
        let values = ctx.sequence_prefix(levels, &Integer::from_i64(2), Default::default())?;
        let x = crate::support::parse(ctx, "x");
        let at = |value, n| {
            ctx.force(ctx.substitute_exact(
                value,
                &[(x, ctx.integer(Integer::from_i64(n))?)],
                SubstituteExactOptions::default(),
            )?)
        };
        assert_eq!(values.len(), 2);
        for (value, expected) in values.into_iter().zip([1, 2]) {
            assert_eq!(at(value, 3)?, ctx.integer(Integer::from_i64(expected))?);
            assert!(matches!(
                at(value, 0).unwrap_err().kind,
                ErrorKind::Undefined { .. }
            ));
        }
        Ok(())
    });
}

/// `L = [1]` doesn't show that `[1/y]` has no decomposition at `y = 0`.
#[test]
fn a_factor_keeps_the_domain_of_the_decomposition() {
    with_ctx(|ctx| {
        let a = matrix(ctx, &[&["1/y"]]);
        let lu = ctx.decomposition(a, DecompositionKind::Lu, Default::default())?;
        let factor = |letter| {
            let factor = ctx.decomposition_factor(lu, letter, Default::default())?;
            Ok::<_, Error>(crate::support::text(ctx, factor))
        };
        assert_eq!(factor("L")?, "matrix((1,))  (y ≠ 0)");
        assert_eq!(factor("U")?, "matrix((1/y,))");
        Ok(())
    });
}

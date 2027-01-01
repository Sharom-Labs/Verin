//! Entries with function calls, read into the entry domain as opaque
//! generators: on seeded random systems, solutions satisfy `A·x = b` at
//! exact random points (each generator replaced by its own rational), and
//! quotients are written in lowest terms exactly as `cancel` writes them,
//! also when the determinant has a monomial factor (a mass or a length
//! common to a column, as in PyDy's pendulum).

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
        (self.next() % 7) as i64 - 3
    }

    /// `a + b·sin(x) + c·cos(y)·z + d·z²`, many coefficients zero.
    fn entry(&mut self) -> String {
        format!(
            "{} + ({})*sin(x) + ({})*cos(y)*z + ({})*z^2",
            self.small(),
            self.small() / 2,
            self.small() / 2,
            self.small() / 3
        )
    }

    /// A rational `p/q` with `q` in 1..=5.
    fn point(&mut self, ctx: &Ctx<'_>) -> Expr {
        parse(
            ctx,
            &format!("{}/{}", self.small() * 3 + 1, 1 + self.next() % 5),
        )
    }
}

fn unguarded(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Guarded { value, .. } => value,
        _ => e,
    })
}

/// An explicit column's entries.
fn column(ctx: &Ctx<'_>, m: Expr) -> Result<Vec<Expr>, Error> {
    let NodeView::Call { arguments, .. } = ctx.view(unguarded(ctx, m)?)? else {
        panic!("not a matrix: {}", text(ctx, m));
    };
    let mut values = Vec::new();
    for &row in arguments {
        let NodeView::Call { arguments, .. } = ctx.view(row)? else {
            panic!("not a row");
        };
        values.push(arguments[0]);
    }
    Ok(values)
}

/// Solves seeded random systems of these sizes and checks each solution at
/// `points` exact points; returns how many points were checked.
fn check_systems(ctx: &Ctx<'_>, seed: u64, sizes: &[usize], points: usize) -> Result<usize, Error> {
    let mut random = Random(seed);
    let generators = [parse(ctx, "sin(x)"), parse(ctx, "cos(y)"), parse(ctx, "z")];
    let mut checked = 0;
    for &size in sizes {
        let rows: Vec<Vec<Expr>> = (0..size)
            .map(|_| (0..size).map(|_| parse(ctx, &random.entry())).collect())
            .collect();
        let right: Vec<Vec<Expr>> = (0..size)
            .map(|_| vec![parse(ctx, &random.entry())])
            .collect();
        let a = ctx.matrix(&rows, MatrixOptions::default())?;
        let b = ctx.matrix(&right, MatrixOptions::default())?;
        let Ok(solution) = solve(ctx, a, b) else {
            continue;
        };
        let x = column(ctx, solution)?;
        for _ in 0..points {
            let point: Vec<(Expr, Expr)> = generators
                .iter()
                .map(|&generator| (generator, random.point(ctx)))
                .collect();
            let at = |e: Expr| {
                ctx.force(ctx.substitute_exact(e, &point, SubstituteExactOptions::default())?)
            };
            let Ok(values) = x.iter().map(|&e| at(e)).collect::<Result<Vec<_>, _>>() else {
                // A pole of the solution: the determinant vanishes here.
                continue;
            };
            for (row, right) in rows.iter().zip(&right) {
                let mut residual = ctx.multiply(parse(ctx, "-1"), at(right[0])?)?;
                for (&entry, &value) in row.iter().zip(&values) {
                    residual = ctx.add(residual, ctx.multiply(at(entry)?, value)?)?;
                }
                assert_eq!(text(ctx, residual), "0");
            }
            checked += 1;
        }
    }
    Ok(checked)
}

#[test]
fn a_solution_satisfies_its_system_at_an_exact_point() {
    with_ctx(|ctx| {
        assert_eq!(check_systems(ctx, 0x5eed_9e01, &[2], 1)?, 1);
        Ok(())
    });
}

#[test]
#[ignore = "slow: property test over seeded systems with generators"]
fn solutions_satisfy_their_systems_at_exact_points() {
    with_plain_ctx(|ctx| {
        let checked = check_systems(ctx, 0x5eed_9e03, &[2, 2, 3, 3, 4], 3)?;
        assert!(checked >= 9, "only {checked} points checked");
        Ok(())
    });
}

#[test]
#[ignore = "slow: property test over seeded systems with generators"]
fn quotients_are_written_as_cancel_writes_them() {
    let mut random = Random(0x5eed_9e02);
    with_plain_ctx(|ctx| {
        // Columns with a common monomial factor make the determinant a
        // monomial times the rest.
        let mut checked = 0;
        for scale in ["l", "l^2*m", "m*sin(x)"] {
            let entry = |random: &mut Random, scaled: bool| {
                let base = random.entry();
                parse(
                    ctx,
                    &if scaled {
                        format!("({scale})*({base})")
                    } else {
                        base
                    },
                )
            };
            let (p, q) = (entry(&mut random, false), entry(&mut random, true));
            let (r, s) = (entry(&mut random, false), entry(&mut random, true));
            let (e, f) = (entry(&mut random, true), entry(&mut random, false));
            let a = ctx.matrix(&[vec![p, q], vec![r, s]], MatrixOptions::default())?;
            let b = ctx.matrix(&[vec![e], vec![f]], MatrixOptions::default())?;
            let Ok(solution) = solve(ctx, a, b) else {
                continue;
            };
            let x = column(ctx, solution)?;
            // Cramer's rule, cancelled.
            let minus = parse(ctx, "-1");
            let cross = |a: Expr, d: Expr, b: Expr, c: Expr| -> Result<Expr, Error> {
                ctx.add(
                    ctx.multiply(a, d)?,
                    ctx.multiply(minus, ctx.multiply(b, c)?)?,
                )
            };
            let det = cross(p, s, q, r)?;
            let inverse = ctx.power(det, minus)?;
            for (value, numerator) in x.iter().zip([cross(e, s, q, f)?, cross(p, f, e, r)?]) {
                let expected =
                    ctx.cancel(ctx.multiply(numerator, inverse)?, CancelOptions::default())?;
                assert_eq!(text(ctx, *value), text(ctx, unguarded(ctx, expected)?));
                checked += 1;
            }
        }
        assert_eq!(checked, 6);
        Ok(())
    });
}

#[test]
fn sparse_symbolic_solve_agrees_with_solving_after_specialization() {
    with_ctx(|ctx| {
        let a = matrix(
            ctx,
            &[
                &["0", "a+b", "c", "d"],
                &["e", "f/2", "0", "0"],
                &["g", "0", "h", "0"],
                &["0", "i", "0", "j"],
            ],
        );
        let b = matrix(ctx, &[&["p"], &["q"], &["r"], &["s"]]);
        let symbolic = solve(ctx, a, b)?;
        let bindings = [
            ("a", "1"),
            ("b", "2"),
            ("c", "3"),
            ("d", "4"),
            ("e", "5"),
            ("f", "-2"),
            ("g", "3"),
            ("h", "6"),
            ("i", "2"),
            ("j", "7"),
            ("p", "1"),
            ("q", "-3"),
            ("r", "4"),
            ("s", "2"),
        ];
        let point: Vec<_> = bindings
            .iter()
            .map(|&(name, value)| (parse(ctx, name), parse(ctx, value)))
            .collect();
        let at =
            |e| ctx.force(ctx.substitute_exact(e, &point, SubstituteExactOptions::default())?);
        let specialized = solve(ctx, at(a)?, at(b)?)?;
        assert_eq!(column(ctx, at(symbolic)?)?, column(ctx, specialized)?);
        Ok(())
    });
}

// The coefficients of `a` have coprime polynomial parts, though at all
// ones their values (8 and 32) make the divisibility check inconclusive.
const SPECIALIZATION_DENOMINATOR: &str = "a*(u+v+w+x+y+z+s+t)+(1+b)*(1+c)*(1+e)*(1+f)*(1+g)";

fn solve_cancels(denominator: &str) {
    with_ctx(|ctx| {
        let d = parse(ctx, denominator);
        let (zero, one) = (parse(ctx, "0"), parse(ctx, "1"));
        let q = parse(ctx, "a+1");
        let a = ctx.matrix(&[vec![d, one], vec![zero, one]], MatrixOptions::default())?;
        let top = ctx.add(ctx.multiply(d, q)?, one)?;
        let b = ctx.matrix(&[vec![top], vec![one]], MatrixOptions::default())?;
        assert_eq!(column(ctx, solve(ctx, a, b)?)?, [q, one]);
        Ok(())
    });
}

#[test]
fn exact_symbolic_solve_cancels_a_nontrivial_denominator() {
    solve_cancels("a*(u+v)+(1+b)*(1+c)");
}

#[test]
#[ignore = "slow: a denominator in fourteen symbols"]
fn exact_symbolic_solve_cancels_a_denominator_in_many_symbols() {
    solve_cancels(SPECIALIZATION_DENOMINATOR);
}

#[test]
fn exact_symbolic_solve_keeps_an_uncancelled_denominator() {
    with_ctx(|ctx| {
        let a = matrix(ctx, &[&[SPECIALIZATION_DENOMINATOR, "1"], &["0", "1"]]);
        let b = matrix(ctx, &[&["2"], &["1"]]);
        let solution = column(ctx, solve(ctx, a, b)?)?;
        let one = parse(ctx, "1");
        let at_ones = [
            "a", "b", "c", "e", "f", "g", "s", "t", "u", "v", "w", "x", "y", "z",
        ]
        .map(|variable| (parse(ctx, variable), one));
        let specialized = ctx.force(ctx.substitute_exact(
            solution[0],
            &at_ones,
            SubstituteExactOptions::default(),
        )?)?;
        assert_eq!(specialized, parse(ctx, "1/40"));
        Ok(())
    });
}

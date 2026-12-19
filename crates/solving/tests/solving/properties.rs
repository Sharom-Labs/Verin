//! Properties: for random linear systems and polynomials, every solution
//! substitutes back (the checker raises `ClaimRefuted` otherwise), and a
//! complex polynomial has no missing roots in the counted fragment.
use crate::engine::{EvidenceLevel, SolvingOperations};
use crate::support::*;

struct Generator(u64);

impl Generator {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 33
    }

    fn small(&mut self) -> i64 {
        (self.next() % 7) as i64 - 3
    }

    fn linear_system(&mut self, size: usize) -> String {
        let names = ["x", "y", "z"];
        let mut equations = Vec::new();
        for _ in 0..size {
            let terms: Vec<String> = names[..size]
                .iter()
                .map(|name| format!("({})*{name}", self.small()))
                .collect();
            equations.push(format!("{} = {}", terms.join(" + "), self.small()));
        }
        equations.join(" ∧ ")
    }

    /// A product of small linear and quadratic factors, some repeated.
    fn polynomial(&mut self) -> String {
        let count = 1 + self.next() % 3;
        let mut factors = Vec::new();
        for _ in 0..count {
            let factor = if self.next().is_multiple_of(2) {
                format!("(x + ({}))", self.small())
            } else {
                format!("(x^2 + ({})*x + ({}))", self.small(), self.small())
            };
            factors.push(format!("{factor}^{}", 1 + self.next() % 2));
        }
        factors.join("*")
    }
}

#[test]
#[ignore = "slow: property test over random linear systems"]
fn linear_solutions_substitute_back() {
    let mut generator = Generator(17);
    for _ in 0..40 {
        let size = 1 + (generator.next() % 3) as usize;
        let system = generator.linear_system(size);
        let unknowns = ["x", "y", "z"][..size].join(", ");
        let (level, empty) = evidence_and_empty(&[], &system, &unknowns);
        // A count proves a univariate answer; a system only has member
        // evidence, and an empty system answer has no member to check.
        let expected = if size == 1 {
            EvidenceLevel::VerinProved
        } else if empty {
            EvidenceLevel::Unsupported
        } else {
            EvidenceLevel::NumericallyChecked
        };
        assert_eq!(level, expected, "{system}");
    }
}

#[test]
#[ignore = "slow: property test over random polynomials"]
fn polynomial_solutions_substitute_back_and_count_the_distinct_roots() {
    let mut generator = Generator(5);
    for _ in 0..30 {
        let polynomial = generator.polynomial();
        // The checker counts the distinct roots (deg p − deg gcd(p, p′))
        // and raises `ClaimRefuted` if any is missing.
        let level = evidence(&[], &polynomial, "x");
        assert!(
            matches!(
                level,
                EvidenceLevel::VerinProved | EvidenceLevel::NumericallyChecked
            ),
            "{polynomial}: {level:?}"
        );
    }
}

#[test]
#[ignore = "slow: property test over random real polynomials"]
fn real_solutions_are_real_roots() {
    let mut generator = Generator(11);
    for _ in 0..20 {
        let polynomial = generator.polynomial();
        let (level, empty) = evidence_and_empty(&[("x", "Reals")], &polynomial, "x");
        let expected = if empty {
            EvidenceLevel::Unsupported
        } else {
            EvidenceLevel::NumericallyChecked
        };
        assert_eq!(level, expected, "{polynomial}");
    }
}

#[test]
#[ignore = "slow: many factorizations and independent eliminations"]
fn lu_and_gauss_describe_the_same_solution_space() {
    let mut rng = Generator(90713);
    for n in 1..=3 {
        for _ in 0..32 {
            let system = rng.linear_system(n);
            let names = ["x", "y", "z"][..n].join(",");
            with_ctx(|ctx| {
                let lu = solve_with(ctx, &system, &names, "lu")?;
                let gauss = solve_with(ctx, &system, &names, "gauss")?;
                assert_eq!(lu, gauss, "{system}");
                Ok(())
            });
        }
    }
}

#[test]
#[ignore = "slow: project and lift several systems"]
fn resultant_preserves_exact_fibres() {
    for k in 1..6 {
        let input = format!("x^2 + y^2 = {} ∧ x + y = 0", 2 * k * k);
        with_ctx(|ctx| {
            let r = solve_with(ctx, &input, "x, y", "resultant")?;
            let expected = solve_with(ctx, &input, "x, y", "groebner")?;
            assert_eq!(r, expected, "{input}");
            assert_eq!(ctx.solution_values(r, Default::default())?.len(), 2);
            Ok(())
        });
    }
}

#[test]
#[ignore = "slow: exact elimination and branch checks at random roots"]
fn radical_equations_keep_the_known_root_and_not_its_extraneous_companion() {
    let mut rng = Generator(2081);
    with_plain_ctx(|ctx| {
        // With y = sqrt(x - a), the two projected branches correspond to
        // y = k and y = 1 - k. The latter is negative for k > 1.
        for _ in 0..32 {
            let a = 1 + (rng.next() % 19) as i64;
            let k = 2 + (rng.next() % 13) as i64;
            let root = a + k * k;
            let equation = format!("sqrt(x - {a}) = x - {}", root - k);
            let second = k + 1;
            let system = format!(
                "{equation} ∧ sqrt(x - ({})) = {second}",
                root - second * second
            );
            for eq in [&equation, &system] {
                let result = solve_with(ctx, eq, "x", "auto")?;
                assert_eq!(
                    ctx.solution_values(result, Default::default())?,
                    vec![vec![parse(ctx, &root.to_string())]],
                    "{eq}",
                );
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: random multi-cut sign charts with known endpoints"]
fn irrational_sign_cells_have_the_expected_boundaries() {
    use crate::engine::NodeView;

    let mut rng = Generator(2141);
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        for _ in 0..28 {
            let center = (rng.next() % 31) as i64 - 15;
            let k = 2 + (rng.next() % 7) as i64;
            let low = k * k + 1;
            let high = k * k + 2;
            let eq = format!("(x - ({center}))^2 > {low} ∧ (x - ({center}))^2 <= {high}");
            let result = solve_with(ctx, &eq, "x", "auto")?;
            let mut actual = Vec::new();
            for symbol in ctx.solution_introduced_symbols(result, Default::default())? {
                let NodeView::Symbol(id) = ctx.view(symbol)? else {
                    unreachable!()
                };
                actual.push(ctx.symbol_definition(id)?.domain.unwrap());
            }
            let left = parse(
                ctx,
                &format!("Interval({center} - sqrt({high}), {center} - sqrt({low}), false, true)"),
            );
            let right = parse(
                ctx,
                &format!("Interval({center} + sqrt({low}), {center} + sqrt({high}), true, false)"),
            );
            assert_eq!(actual.len(), 2, "{}", cases_text(ctx, result));
            assert!(
                actual.contains(&left) && actual.contains(&right),
                "{}",
                cases_text(ctx, result)
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: lattice coverage and exact substitution on random integer systems"]
fn integer_linear_families_cover_known_solutions_and_stay_integral() {
    use crate::engine::{Expr, NodeView, RewritingOperations};

    let mut rng = Generator(10223);
    with_plain_ctx(|ctx| {
        declare(
            ctx,
            &[("x", "Integers"), ("y", "Integers"), ("z", "Integers")],
        );
        let vars = ["x", "y", "z"].map(|s| parse(ctx, s));
        for _ in 0..36 {
            let (a, b) = (2 + (rng.next() % 11) as i64, 2 + (rng.next() % 11) as i64);
            let target = std::array::from_fn::<_, 3, _>(|_| rng.small());
            let [x0, y0, z0] = target;
            let eq = format!(
                "{a}*x + {b}*y + 2*z = {} ∧ -{b}*x + {a}*y + z = {}",
                a * x0 + b * y0 + 2 * z0,
                -b * x0 + a * y0 + z0
            );
            let solution = solve_with(ctx, &eq, "x,y,z", "auto")?;
            let [n] = ctx.solution_introduced_symbols(solution, Default::default())?[..] else {
                panic!("expected one independent integer parameter for {eq}");
            };
            let general = ctx.solution_general(solution, Default::default())?;
            let exprs = vars.map(|v| general.iter().find(|p| p[0] == v).unwrap()[1]);
            let evaluate = |n_value: i64| -> Result<[i64; 3], crate::engine::Error> {
                let m = parse(ctx, &n_value.to_string());
                let mut data = [0; 3];
                for (e, coord) in exprs.into_iter().zip(&mut data) {
                    let at: Expr = ctx.substitute(e, &[(n, m)], Default::default())?;
                    let NodeView::Integer(q) = ctx.view(at)? else {
                        panic!("noninteger member for {eq}: {}", text(ctx, at));
                    };
                    *coord = q.to_i64().unwrap();
                }
                Ok(data)
            };
            for n_value in [-3, 0, 1, 4] {
                let [x, y, z] = evaluate(n_value)?;
                assert_eq!(a * x + b * y + 2 * z, a * x0 + b * y0 + 2 * z0);
                assert_eq!(-b * x + a * y + z, -b * x0 + a * y0 + z0);
            }
            // Recover the parameter from a changing coordinate and check
            // that it gives the independently planted integer solution.
            let origin = evaluate(0)?;
            let step = evaluate(1)?;
            let i = (0..3).find(|&i| origin[i] != step[i]).unwrap();
            let delta = step[i] - origin[i];
            assert_eq!((target[i] - origin[i]) % delta, 0, "{eq}");
            assert_eq!(evaluate((target[i] - origin[i]) / delta)?, target, "{eq}");
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: compare random definite conics with a bounded grid oracle"]
fn definite_quadratic_slices_cover_complete_integer_conics() {
    use crate::engine::NodeView;

    let mut rng = Generator(3212);
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Integers"), ("y", "Integers")]);
        for _ in 0..28 {
            let (u, v) = (rng.small(), rng.small());
            let (h, k) = (rng.small(), rng.small());
            let n = u * u + u * v + v * v;
            let eq = format!("(x-({h}))^2 + (x-({h}))*(y-({k})) + (y-({k}))^2 = {n}");
            let result = solve_with(ctx, &eq, "x,y", "auto")?;
            let values = ctx.solution_values(result, Default::default())?;
            let mut got = Vec::new();
            for pair in values {
                let (NodeView::Integer(a), NodeView::Integer(b)) =
                    (ctx.view(pair[0])?, ctx.view(pair[1])?)
                else {
                    panic!("noninteger solution for {eq}");
                };
                got.push((a.to_i64().unwrap(), b.to_i64().unwrap()));
            }
            got.sort_unstable();
            let mut expected = Vec::new();
            // u² + uv + v² ≥ (u² + v²)/2 and n ≤ 27.
            for x in -8..=8 {
                for y in -8..=8 {
                    if x * x + x * y + y * y == n {
                        expected.push((x + h, y + k));
                    }
                }
            }
            assert_eq!(got, expected, "{eq}");
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: exact evaluation of several integer powers of quadratic units"]
fn pell_families_cover_planted_units_and_their_members_substitute_back() {
    use crate::engine::{AlgebraicNumbersOperations, NodeView, RewritingOperations};

    let mut rng = Generator(7081);
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Integers"), ("y", "Integers")]);
        for _ in 0..16 {
            let m = 2 + (rng.next() % 13) as i64;
            let norm = if rng.next().is_multiple_of(2) { 1 } else { -1 };
            let d = m * m - norm;
            let eq = format!("x^2 - {d}*y^2 = {norm}");
            let result = solve_with(ctx, &eq, "x,y", "auto")?;
            let [n] = ctx.solution_introduced_symbols(result, Default::default())?[..] else {
                panic!("no family for {eq}");
            };
            let ans = ctx.solution_set(result, Default::default())?;
            let NodeView::Call {
                arguments: families,
                ..
            } = ctx.view(ans)?
            else {
                panic!("no solution set for {eq}");
            };
            let mut members = Vec::new();
            for &image in families {
                let NodeView::Call {
                    arguments: [pair, ..],
                    ..
                } = ctx.view(image)?
                else {
                    unreachable!()
                };
                let NodeView::Call {
                    arguments: [x, y], ..
                } = ctx.view(*pair)?
                else {
                    unreachable!()
                };
                for k in [-1, 0, 1] {
                    let at = [(n, parse(ctx, &k.to_string()))];
                    let read = |e| -> Result<i64, crate::engine::Error> {
                        let expr = ctx.substitute(e, &at, Default::default())?;
                        let canonical = ctx.to_root(expr, Default::default())?;
                        let NodeView::Integer(i) = ctx.view(canonical)? else {
                            panic!("not an integer: {}", text(ctx, canonical));
                        };
                        Ok(i.to_i64().unwrap())
                    };
                    let (x, y) = (read(*x)?, read(*y)?);
                    assert_eq!(x * x - d * y * y, norm, "{eq}");
                    members.push((x, y));
                }
            }
            assert!(
                members.contains(&(m, 1)) && members.contains(&(-m, -1)),
                "{eq}"
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: all canonical pairs for random planted congruences"]
fn linear_congruence_solutions_match_modular_substitution() {
    use crate::engine::{Integer, NodeView, SolveOptions};

    let mut rng = Generator(41559);
    with_plain_ctx(|ctx| {
        let vars = [parse(ctx, "x"), parse(ctx, "y")];
        for _ in 0..45 {
            let m = 1 + (rng.next() % 17) as i64;
            let (a, b, c, d) = (rng.small(), rng.small(), rng.small(), rng.small());
            let (x0, y0) = (rng.small(), rng.small());
            let (p, q) = (a * x0 + b * y0, c * x0 + d * y0);
            let eq = format!("({a})*x + ({b})*y = {p} ∧ ({c})*x + ({d})*y = {q}");
            let sol = ctx.solve(
                parse(ctx, &eq),
                &vars,
                SolveOptions {
                    modulus: Some(Integer::from_i64(m)),
                    ..Default::default()
                },
            )?;
            let mut got = Vec::new();
            for pair in ctx.solution_values(sol, Default::default())? {
                let (NodeView::Integer(a), NodeView::Integer(b)) =
                    (ctx.view(pair[0])?, ctx.view(pair[1])?)
                else {
                    panic!("noninteger residue for {eq} (mod {m})");
                };
                got.push((a.to_i64().unwrap(), b.to_i64().unwrap()));
            }
            got.sort_unstable();
            let mut expected = Vec::new();
            for x in 0..m {
                for y in 0..m {
                    if (a * x + b * y - p) % m == 0 && (c * x + d * y - q) % m == 0 {
                        expected.push((x, y));
                    }
                }
            }
            assert_eq!(got, expected, "{eq} (mod {m})");
        }
        Ok(())
    });
}

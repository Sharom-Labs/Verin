//! The statements about solutions on the real line, compared with solutions
//! by the method of Runge and Kutta, for random equations.

use verin_differential_equations::initial_data::PointValue;
use verin_differential_equations::real_line::autonomous::{Behavior, Fate};
use verin_differential_equations::real_line::sturm_liouville::{
    BoundaryCondition, Eigenvalue, Problem, Regular,
};
use verin_differential_equations::real_line::{End, Interval, RationalFunction, existence};
use verin_differential_equations::series::{residual_order, series_solutions};
use verin_polynomials::RationalPolynomial;

use crate::engine::{Ctx, Rational};
use crate::numeric::{Complex, Point, evaluate};
use crate::random::Random;
use crate::support::{equation, operator, parse, with_ctx, with_rational_functions, with_solver};

fn approximate(value: &Rational) -> f64 {
    let part = |text: String| text.parse::<f64>().unwrap();
    part(value.numerator().to_string()) / part(value.denominator().to_string())
}

/// One step for `y' = f(x, y)` in several unknowns.
fn step(f: &dyn Fn(f64, &[f64]) -> Vec<f64>, x: f64, y: &[f64], h: f64) -> Vec<f64> {
    let moved =
        |k: &[f64], t: f64| -> Vec<f64> { y.iter().zip(k).map(|(y, k)| y + t * k).collect() };
    let k1 = f(x, y);
    let k2 = f(x + h / 2.0, &moved(&k1, h / 2.0));
    let k3 = f(x + h / 2.0, &moved(&k2, h / 2.0));
    let k4 = f(x + h, &moved(&k3, h));
    (0..y.len())
        .map(|i| y[i] + h * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]) / 6.0)
        .collect()
}

fn slope_text(random: &mut Random) -> String {
    let n = [1, -1, 2, -3][random.below(4)];
    let m = 1 + random.below(3);
    [
        format!("x + {n}*y^2"),
        format!("({n}*x + y)/({m} + x*y)"),
        format!("{n}*y^3 - x^2"),
        format!("{n}/(y^2 + x + {m})"),
        format!("x*y + {n}/({m} - x)"),
    ][random.below(5)]
    .clone()
}

/// The solution stays in the rectangle as far as it is said to exist.
fn rectangles(seed: u64, count: usize, steps: usize) {
    let mut random = Random(seed);
    for _ in 0..count {
        let slope = slope_text(&mut random);
        let y0 = random.below(3) as f64;
        with_ctx(|ctx| {
            let equation = equation(ctx, &format!("p - ({slope})"));
            let data = [PointValue {
                order: 0,
                at: parse(ctx, "0"),
                value: parse(ctx, &format!("{y0}")),
            }];
            let found = with_solver(ctx, |solver| existence(solver, &equation, &data))?;
            let f = parse(ctx, &slope);
            let value = |x: f64, y: &[f64]| {
                let mut at = Point {
                    values: Vec::new(),
                    base: 0.0,
                };
                at.set(equation.x, Complex::real(x));
                at.set(equation.y(), Complex::real(y[0]));
                vec![evaluate(ctx, f, &at).unwrap().0]
            };
            let (_, rectangle) = found.rectangle.unwrap_or_else(|| panic!("{slope} at {y0}"));
            let (height, bound) = (
                approximate(&rectangle.height),
                approximate(&rectangle.bound),
            );
            for sign in [1.0, -1.0] {
                let h = sign * approximate(&rectangle.half_width) / steps as f64;
                let mut y = vec![y0];
                for index in 0..steps {
                    let x = index as f64 * h;
                    assert!(value(x, &y)[0].abs() <= bound * (1.0 + 1e-9), "{slope}");
                    y = step(&value, x, &y, h);
                    assert!((y[0] - y0).abs() <= height * (1.0 + 1e-9), "{slope}");
                }
            }
            Ok(())
        });
    }
}

#[test]
fn a_solution_stays_in_its_rectangle() {
    rectangles(2, 1, 4);
}

#[test]
#[ignore = "slow: 80 solutions by numbers"]
fn solutions_stay_in_their_rectangles() {
    rectangles(7, 80, 60);
}

#[test]
#[ignore = "slow: 60 long solutions by numbers"]
fn solutions_end_as_foretold() {
    fates(3, 60);
}

/// `y' = p(y)` goes where it is said to go.
fn fates(seed: u64, count: usize) {
    let mut random = Random(seed);
    for _ in 0..count {
        // c (y - r)(y - s), or without one of the factors
        let (r, s) = (random.below(7) as f64 - 3.0, random.below(7) as f64 - 3.0);
        let c = [1.0, -1.0, 2.0][random.below(3)];
        let degree = 1 + random.below(2);
        let p = |y: f64| c * (y - r) * if degree == 2 { y - s } else { 1.0 };
        let y0 = random.below(7) as f64 - 3.5;
        let coefficients = if degree == 2 {
            vec![c * r * s, -c * (r + s), c]
        } else {
            vec![-c * r, c]
        };
        with_ctx(|ctx| {
            let exact = |value: f64| Rational::from_i128_ratio((2.0 * value) as i128, 2).unwrap();
            let found = verin_differential_equations::real_line::autonomous::behavior(
                ctx,
                &RationalPolynomial::new(coefficients.iter().map(|c| exact(*c)).collect()),
                &exact(y0),
            )?;
            let Behavior::Moving {
                increasing,
                forward,
                ..
            } = found
            else {
                panic!("{r} {s} {y0}");
            };
            assert_eq!(increasing, p(y0) > 0.0);
            let (mut y, mut x) = (y0, 0.0);
            while x < 60.0 && y.abs() < 1e6 {
                // Small steps where the solution is fast.
                let h = 0.02 / (1.0 + p(y).abs() / (1.0 + y.abs()));
                y = step(&|_, y| vec![p(y[0])], x, &[y], h)[0];
                x += h;
            }
            match forward {
                Fate::TendsTo(end) => {
                    let End::Root { location, .. } = *end else {
                        panic!("{r} {s}");
                    };
                    assert!(y > approximate(&location.lower) - 0.2);
                    assert!(y < approximate(&location.upper) + 0.2);
                }
                Fate::Unbounded => assert!(degree == 1 && y.abs() >= 1e6),
                Fate::FiniteTime => assert!(degree == 2 && y.abs() >= 1e6 && x < 50.0),
            }
            Ok(())
        });
    }
}

/// The number of zeros in `(0, 1]` of the solution of
/// `-((1 + k x) y')' + q y = λ (1 + m x) y` from the lower condition is the
/// number of eigenvalues up to `λ`.
fn zeros_below(k: f64, q: f64, m: f64, free: bool, value: f64) -> usize {
    let mut state = if free { vec![1.0, 0.0] } else { vec![0.0, 1.0] };
    let f = |x: f64, s: &[f64]| vec![s[1] / (1.0 + k * x), (q - value * (1.0 + m * x)) * s[0]];
    const STEPS: usize = 400;
    let mut count = 0;
    for index in 0..STEPS {
        let h = 1.0 / STEPS as f64;
        let next = step(&f, index as f64 * h, &state, h);
        count += usize::from(state[0] * next[0] < 0.0);
        state = next;
    }
    count
}

fn eigenvalues(seed: u64, count: usize, highest: u32) {
    let mut random = Random(seed);
    for _ in 0..count {
        let (k, q, m) = (
            random.below(3),
            random.below(40) as i64 - 30,
            random.below(3),
        );
        let free = random.below(2) == 0;
        with_ctx(|ctx| {
            let line = |constant: i64, slope: i64| {
                RationalFunction::polynomial(RationalPolynomial::new(
                    [constant, slope]
                        .map(|c| Rational::from_i128_ratio(c.into(), 1).unwrap())
                        .to_vec(),
                ))
            };
            let problem = Problem {
                p: line(1, k as i64),
                q: line(q, 0),
                w: line(1, m as i64),
                on: Interval {
                    lower: Rational::ZERO,
                    upper: Rational::ONE,
                },
                lower: if free {
                    BoundaryCondition::Neumann
                } else {
                    BoundaryCondition::Dirichlet
                },
                upper: BoundaryCondition::Dirichlet,
            };
            let regular = Regular::new(ctx, problem)?.unwrap();
            let zeros = |value: f64| zeros_below(k as f64, q as f64, m as f64, free, value);
            for n in 1..=highest {
                let (least, greatest) = regular.eigenvalue_bounds(ctx, n)?.unwrap();
                assert!(
                    zeros(number(ctx, &least) - 0.01) < n as usize,
                    "{k} {q} {m} {n}"
                );
                assert!(
                    zeros(number(ctx, &greatest) + 0.01) >= n as usize,
                    "{k} {q} {m} {n}"
                );
            }
            if regular.is_uniquely_solvable(ctx)? == Some(true) {
                // No eigenvalue at zero.
                assert_eq!(zeros(-1e-4), zeros(1e-4), "{k} {q} {m}");
            }
            Ok(())
        });
    }
}

fn number(_: &Ctx<'_>, value: &Eigenvalue) -> f64 {
    approximate(&value.pi_squared) * std::f64::consts::PI.powi(2) + approximate(&value.constant)
}

#[test]
fn an_eigenvalue_is_between_its_bounds() {
    eigenvalues(1, 1, 1);
}

#[test]
#[ignore = "slow: 200 eigenvalues by shooting"]
fn eigenvalues_are_between_their_bounds() {
    eigenvalues(5, 50, 4);
}

/// Random equations with a regular singular point at zero, whose exponents
/// are integers, equal, or apart by fractions.
fn series(seed: u64, count: usize, terms: usize) {
    let mut random = Random(seed);
    with_rational_functions(|f, read| {
        for _ in 0..count {
            // (θ - s)(θ - t) y + x (…) = 0
            let (s, t) = (random.below(7) as i64 - 3, random.below(7) as i64 - 3);
            let (s, t) = (format!("({s}/2)"), format!("({t}/2)"));
            let (m, n) = (random.below(5) as i64 - 2, random.below(5) as i64 - 2);
            let coefficients = [
                format!("{s}*{t} + {m}*x + x^2"),
                format!("(1 - {s} - {t})*x + {n}*x^2"),
                format!("x^2*(1 + {m}*x)"),
            ];
            let coefficients: Vec<&str> = coefficients.iter().map(String::as_str).collect();
            let equation = operator(f, read, &coefficients);
            let found = series_solutions(f, &equation, terms)?;
            assert!(found.regular && !found.outside_field);
            assert_eq!(found.solutions.len(), 2, "{coefficients:?}");
            for solution in &found.solutions {
                let order = residual_order(f, &equation, solution)?;
                assert!(order.is_none_or(|order| order >= terms), "{coefficients:?}");
            }
        }
        Ok(())
    });
}

#[test]
fn a_random_series_solves_to_its_order() {
    series(1, 1, 3);
}

#[test]
#[ignore = "slow: 200 random equations"]
fn random_series_solve_to_their_order() {
    series(9, 200, 7);
}

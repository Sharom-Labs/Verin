//! Random equations of every class that the crate solves, seeded. Every
//! family is put back into its equation in floating point, apart from the
//! proof that the crate itself makes, and an answer that claims to be
//! complete must go through random data of the equation.

use verin_differential_equations::build;
use verin_differential_equations::problem::{Answer, Equation, Outcome};

use crate::engine::*;
use crate::numeric::{missed, put_back};
use crate::random::Random;
use crate::support::{equation, parse, with_ctx, with_solver};

/// What the equations of a class showed.
#[derive(Debug, Default)]
struct Count {
    general: usize,
    complete: usize,
}

/// Solves `left = 0` and tests the answer in floating point.
fn examine(left: &str, random: &mut Random, points: usize, count: &mut Count) {
    with_ctx(|ctx| {
        let equation = equation(ctx, left);
        let answer = with_solver(ctx, |solver| {
            verin_differential_equations::solve(solver, &equation)
        })?;
        examine_answer(ctx, left, &equation, &answer, random, points);
        count.general += usize::from(answer.has_general());
        count.complete += usize::from(matches!(
            answer.completeness,
            verin_differential_equations::problem::Completeness::Complete { .. }
        ));
        Ok(())
    });
}

fn examine_answer(
    ctx: &Ctx<'_>,
    left: &str,
    equation: &Equation,
    answer: &Answer,
    random: &mut Random,
    points: usize,
) {
    let parameters: Vec<Expr> = ["a", "b"]
        .map(|name| parse(ctx, name))
        .into_iter()
        .filter(|a| build::mentions(ctx, equation.left, *a).unwrap())
        .collect();
    for family in &answer.families {
        let report = put_back(ctx, equation, &parameters, family, random, points);
        assert!(report.bad.is_empty(), "{left}: {family:?} {:?}", report.bad);
    }
    for attempt in &answer.attempts {
        assert_ne!(attempt.outcome, Outcome::Refuted, "{left}: {attempt:?}");
    }
    let (_, lost) = missed(ctx, equation, &parameters, answer, random, points);
    assert!(lost.is_empty(), "{left}: {lost:?} {:?}", answer.families);
}

fn pick<'a>(random: &mut Random, from: &[&'a str]) -> &'a str {
    from[random.below(from.len())]
}

/// A nonzero integer, or a parameter.
fn coefficient(random: &mut Random) -> String {
    pick(
        random,
        &["1", "2", "(-1)", "(-2)", "3", "a", "b", "(a + 1)", "(1/2)"],
    )
    .into()
}

fn number(random: &mut Random) -> i64 {
    [1, -1, 2, -2, 3, -3][random.below(6)]
}

/// A function of `x`.
fn of_x(random: &mut Random) -> String {
    let (m, l) = (coefficient(random), number(random));
    match random.below(8) {
        0 => m,
        1 => format!("{m}*x"),
        2 => format!("({m}*x^2 + {l})"),
        3 => format!("{m}/x"),
        4 => format!("{m}*exp({l}*x)"),
        5 => format!("{m}*sin(x)"),
        6 => format!("{m}/(x + {l})"),
        _ => format!("{m}*x/(x^2 + 1)"),
    }
}

/// A value of an unknown with its derivative.
fn planted(random: &mut Random) -> (String, String) {
    let (m, l) = (number(random), number(random));
    match random.below(5) {
        0 => (format!("({m}*x + {l})"), format!("{m}")),
        1 => (format!("{m}*x^2"), format!("{}*x", 2 * m)),
        2 => (format!("{m}*exp(x)"), format!("{m}*exp(x)")),
        3 => (format!("{m}/x"), format!("({})/x^2", -m)),
        _ => (format!("1/(x + {l})"), format!("(-1/(x + {l})^2)")),
    }
}

/// An equation of order one of the class.
fn first_order(class: &str, random: &mut Random) -> String {
    let (m, l) = (coefficient(random), number(random));
    match class {
        "separable" => {
            let in_y = [
                format!("(y^2 + {m})"),
                format!("(y + {m})*(y - {l})"),
                format!("exp({l}*y)"),
                "1/y".into(),
                format!("y*(y^2 + {m})"),
                format!("(y + {m})"),
            ];
            format!("p - {}*{}", of_x(random), in_y[random.below(6)])
        }
        "linear" => {
            let (f, (value, slope)) = (of_x(random), planted(random));
            format!("p - {slope} + {f}*(y - {value})")
        }
        "bernoulli" => {
            let power = pick(random, &["2", "3", "4", "(-1)", "(-2)"]);
            format!("p - {}*y - {}*y^{power}", of_x(random), of_x(random))
        }
        "homogeneous" => {
            let slope = [
                format!("({m}*x + {l}*y)/(x + y)"),
                format!("y/x + {m}*y^2/x^2"),
                format!("y/x + {l}*x/y"),
                "y/x + exp(-y/x)".into(),
            ];
            format!("p - {}", slope[random.below(4)])
        }
        "shifted" => {
            let (b, c) = (number(random), number(random));
            format!("p - (x + {l}*y + {b})/({c}*x - y + 1)")
        }
        "affine" => {
            let w = format!("(y + {m}*x + {l})");
            let slope = pick(random, &["W^2", "1/W", "exp(W)", "W^2 + 1", "1/W^2"]);
            format!("p - {}", slope.replace('W', &w))
        }
        "riccati" => {
            let ((value, slope), f, g) = (planted(random), of_x(random), number(random));
            format!("p - {slope} - {f}*(y - {value}) - {g}*(y^2 - ({value})^2)")
        }
        "clairaut" => {
            let f = pick(random, &["p^2", "1/p", "p^3", "sqrt(1 + p^2)", "exp(p)"]);
            format!("y - x*p - {m}*{f}")
        }
        "lagrange" => {
            let (f, g) = (
                pick(random, &["2*p", "(-p)", "p^2", "3*p"]),
                pick(random, &["p^2", "p", "p^3"]),
            );
            format!("y - x*{f} - {m}*{g}")
        }
        "degree" => {
            let mut slope = || {
                let m = number(random);
                [
                    format!("{m}*x"),
                    format!("{m}*y"),
                    "y/x".into(),
                    "(x + y)".into(),
                    format!("{m}"),
                ][random.below(5)]
                .clone()
            };
            format!("(p - {})*(p - {})", slope(), slope())
        }
        "square" => {
            let f = ["y", "y^2 + M", "x*y", "1 - y^2", "y*(y + M)", "M*x", "y^3"];
            format!("p^2 - ({})", pick(random, &f).replace('M', &l.to_string()))
        }
        _ => unreachable!("{class}"),
    }
}

/// `μ (F_x + F_y p) = 0` for a polynomial `F`.
fn exact(random: &mut Random) -> String {
    let m = coefficient(random);
    let (mut by_x, mut by_y) = (format!("{m}*y"), format!("{m}*x"));
    for _ in 0..2 {
        let (i, j, n) = (random.below(3), 1 + random.below(3), number(random));
        if i > 0 {
            by_x += &format!(" + {n}*{i}*x^{}*y^{j}", i - 1);
        }
        by_y += &format!(" + {n}*{j}*x^{i}*y^{}", j - 1);
    }
    let factor = pick(random, &["1", "x", "y", "exp(x)", "x*y"]);
    format!("{factor}*({by_x} + ({by_y})*p)")
}

/// A linear equation of order two or three, by its factors `D - u`.
fn linear(class: &str, random: &mut Random) -> String {
    let (m, n, l) = (number(random), number(random), number(random));
    let right = pick(random, &["0", "1", "x", "exp(x)", "sin(x)", "x*exp(-x)"]);
    match class {
        "constant" => match random.below(4) {
            0 => format!("q - ({m})*p + ({n})*y - {right}"),
            1 => format!("q - 2*({m})*p + ({m})^2*y - {right}"),
            2 => format!("q + {}^2*y - {right}", coefficient(random)),
            _ => format!("q - (a + {n})*p + a*{n}*y - {right}"),
        },
        "third" => {
            // (D - m)((D - n)² + l²) or (D - m)²(D - n)
            let (s, t) = if random.below(2) == 0 {
                (2 * n, n * n + l * l)
            } else {
                (m + n, m * n)
            };
            format!("r - ({})*q + ({})*p - ({})*y", m + s, m * s + t, m * t)
        }
        "euler" => {
            let c = coefficient(random);
            let right = pick(random, &["0", "1", "x", "x^2", "log(x)"]);
            format!("x^2*q + {m}*x*p + {c}*y - {right}")
        }
        "reducible" => {
            // (D - u)(D - v) y = y'' - (u + v) y' + (u v - v') y
            let mut rate = || {
                let m = number(random);
                match random.below(5) {
                    0 => (format!("{m}/x"), format!("({})/x^2", -m)),
                    1 => (format!("{m}"), "0".into()),
                    2 => (format!("{m}*x"), format!("{m}")),
                    3 => (format!("{m}/(x + 1)"), format!("({})/(x + 1)^2", -m)),
                    _ => (format!("{m}/(2*x)"), format!("({})/(2*x^2)", -m)),
                }
            };
            let ((u, _), (v, slope)) = (rate(), rate());
            format!("q - ({u} + {v})*p + ({u}*{v} - {slope})*y")
        }
        _ => unreachable!("{class}"),
    }
}

fn second_order(random: &mut Random) -> String {
    let (m, n) = (number(random), coefficient(random));
    [
        format!("q - {n}*p^2"),
        format!("x*q - {m}*p - {n}*x"),
        format!("y*q - {m}*p^2"),
        format!("q - {n}*y^3"),
        format!("q + {m}*p^2/y"),
        format!("x*y*q + x*p^2 - {m}*y*p"),
        format!("q - p*({n} + 2*y)"),
        format!("q - {n}*exp(y)"),
    ][random.below(8)]
    .clone()
}

fn attack(class: &str, seed: u64, equations: usize, points: usize) -> Count {
    let mut random = Random(seed);
    let mut count = Count::default();
    for _ in 0..equations {
        let left = match class {
            "exact" => exact(&mut random),
            "constant" | "third" | "euler" | "reducible" => linear(class, &mut random),
            "second" => second_order(&mut random),
            _ => first_order(class, &mut random),
        };
        examine(&left, &mut random, points, &mut count);
    }
    count
}

macro_rules! classes {
    ($($name:ident: $seed:literal, $reason:literal, $general:literal, $complete:literal;)*) => {
        $(mod $name {
            use super::{Count, attack};

            #[test]
            fn one_equation() {
                assert_eq!(attack(stringify!($name), $seed, 1, 2).general, 1);
            }

            #[test]
            #[ignore = $reason]
            fn many_equations() {
                let found = attack(stringify!($name), 100, 40, 9);
                let least = Count { general: $general, complete: $complete };
                assert!(
                    found.general >= least.general && found.complete >= least.complete,
                    "{found:?}"
                );
            }
        })*
    };
}

classes! {
    separable: 1, "slow: 40 random equations", 40, 0;
    linear: 1, "slow: 40 random equations", 40, 0;
    bernoulli: 1, "slow: 40 random equations", 40, 0;
    homogeneous: 1, "slow: 40 random equations", 40, 0;
    shifted: 1, "slow: 40 random equations", 40, 0;
    affine: 1, "slow: 40 random equations", 40, 0;
    exact: 1, "slow: 40 random equations", 40, 0;
    riccati: 1, "slow: 40 random equations", 40, 0;
    clairaut: 1, "slow: 40 random equations", 40, 0;
    lagrange: 1, "slow: 40 random equations", 40, 0;
    degree: 1, "slow: 40 random equations", 40, 0;
    square: 1, "slow: 40 random equations", 40, 0;
    constant: 1, "slow: 40 random equations", 40, 0;
    third: 1, "slow: 40 random equations", 40, 0;
    euler: 1, "slow: 40 random equations", 40, 0;
    reducible: 1, "slow: 40 random equations", 40, 0;
    second: 1, "slow: 40 random equations", 40, 0;
}

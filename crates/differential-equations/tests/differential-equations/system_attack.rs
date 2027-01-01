//! Random linear systems with known solutions, seeded: every family is put
//! back in floating point, and the columns of a general one must be
//! independent wherever its conditions hold.

use verin_differential_equations::build;
use verin_differential_equations::system::{self, LinearSystem, SystemFamily};
use verin_differential_equations::variable_system;

use crate::engine::*;
use crate::numeric::{Complex, Point, evaluate, holds, random_point};
use crate::random::Random;
use crate::support::{equation, parse, text, with_ctx, with_solver};

type Matrix = Vec<Vec<i64>>;

fn multiply(a: &Matrix, b: &Matrix) -> Matrix {
    let entry = |row: &Vec<i64>, j: usize| row.iter().zip(b).map(|(x, r)| x * r[j]).sum();
    a.iter()
        .map(|row| (0..b.len()).map(|j| entry(row, j)).collect())
        .collect()
}

/// A random matrix of determinant one, and its inverse.
fn change(random: &mut Random, n: usize) -> (Matrix, Matrix) {
    let one: Matrix = (0..n)
        .map(|i| (0..n).map(|j| i64::from(i == j)).collect())
        .collect();
    let (mut p, mut inverse) = (one.clone(), one.clone());
    for _ in 0..3 {
        let i = random.below(n);
        let j = (i + 1 + random.below(n - 1)) % n;
        let value = [1, -1, 2][random.below(3)];
        let (mut step, mut back) = (one.clone(), one.clone());
        step[i][j] = value;
        back[i][j] = -value;
        p = multiply(&p, &step);
        inverse = multiply(&back, &inverse);
    }
    (p, inverse)
}

/// `P J P⁻¹` with eigenvalues that are equal, different, or complex.
fn constant_matrix(random: &mut Random, n: usize) -> Matrix {
    let mut a = vec![vec![0; n]; n];
    for (i, row) in a.iter_mut().enumerate() {
        row[i] = random.below(5) as i64 - 2;
    }
    match random.below(3) {
        0 => {
            a[1][1] = a[0][0];
            a[0][1] = 1;
        }
        1 => {
            a[1][1] = a[0][0];
            (a[0][1], a[1][0]) = (2, -2);
        }
        _ => {}
    }
    let (p, inverse) = change(random, n);
    multiply(&multiply(&p, &a), &inverse)
}

fn point(random: &mut Random, symbols: &[Expr], x: Expr) -> Point {
    let mut at = random_point(random, symbols);
    at.base = 0.98 * at.get(x).unwrap().0;
    at
}

/// Whether the claims are made at the point.
fn applies(ctx: &Ctx<'_>, family: &SystemFamily, at: &Point) -> bool {
    family
        .conditions
        .iter()
        .all(|c| holds(ctx, *c, at) == Ok(true))
        && family
            .nonzero
            .iter()
            .all(|e| evaluate(ctx, *e, at).is_ok_and(|value| value.size() > 1e-6))
}

fn texts(ctx: &Ctx<'_>, all: &[Expr]) -> Vec<String> {
    all.iter().map(|e| text(ctx, *e)).collect()
}

fn examine(
    ctx: &Ctx<'_>,
    system: &LinearSystem,
    family: &SystemFamily,
    random: &mut Random,
    points: usize,
) {
    let parameters = ["a", "b"].map(|name| parse(ctx, name));
    let mut symbols = vec![system.x];
    symbols.extend(parameters);
    symbols.extend(&family.constants);
    let slopes: Vec<Expr> = family
        .values
        .iter()
        .map(|value| build::derivative(ctx, *value, system.x).unwrap())
        .collect();
    let value = |e: Expr, at: &Point| {
        evaluate(ctx, e, at).unwrap_or_else(|missing| {
            let (values, conditions, nonzero) = (
                texts(ctx, &family.values),
                texts(ctx, &family.conditions),
                texts(ctx, &family.nonzero),
            );
            panic!(
                "{missing:?} {} {values:?} {conditions:?} {nonzero:?} {at:?}",
                text(ctx, e)
            )
        })
    };
    for index in 0..points {
        let mut at = point(random, &symbols, system.x);
        if index % 2 == 1 {
            for parameter in parameters {
                at.set(parameter, Complex::real(random.below(5) as f64 - 2.0));
            }
        }
        if !applies(ctx, family, &at) {
            continue;
        }
        let y: Vec<Complex> = family.values.iter().map(|e| value(*e, &at)).collect();
        for (row, slope) in slopes.iter().enumerate() {
            let slope = value(*slope, &at);
            let right = value(system.right[row], &at);
            let (mut sum, mut size) = (slope.subtract(right), 1.0 + slope.size() + right.size());
            for (entry, y) in system.matrix[row].iter().zip(&y) {
                let term = value(*entry, &at).multiply(*y);
                sum = sum.subtract(term);
                size += term.size();
            }
            assert!(sum.size() < 1e-6 * size, "{system:?} {family:?} {at:?}");
        }
        if family.is_general {
            assert!(is_independent(ctx, family, &at), "{family:?} {at:?}");
        }
    }
}

/// Whether the solutions for the constants `(1, 0, …)`, `(0, 1, …)`, … are
/// independent at the point.
fn is_independent(ctx: &Ctx<'_>, family: &SystemFamily, at: &Point) -> bool {
    let n = family.constants.len();
    let with = |chosen: Option<usize>| -> Vec<Complex> {
        let values: Vec<(Expr, f64)> = family
            .constants
            .iter()
            .enumerate()
            .map(|(index, c)| (*c, f64::from(chosen == Some(index))))
            .collect();
        let at = at.with(&values);
        family
            .values
            .iter()
            .map(|e| evaluate(ctx, *e, &at).unwrap())
            .collect()
    };
    let rest = with(None);
    let mut rows: Vec<Vec<f64>> = (0..n)
        .map(|index| {
            let column = with(Some(index));
            let row: Vec<f64> = column
                .iter()
                .zip(&rest)
                .map(|(a, b)| a.subtract(*b).0)
                .collect();
            let size = row
                .iter()
                .fold(0.0, |size: f64, value| size.max(value.abs()));
            row.iter().map(|value| value / size).collect()
        })
        .collect();
    let mut determinant = 1.0;
    for column in 0..n {
        let largest = (column..n)
            .max_by(|a, b| rows[*a][column].abs().total_cmp(&rows[*b][column].abs()))
            .unwrap();
        rows.swap(column, largest);
        determinant *= rows[column][column];
        let pivot = rows[column].clone();
        for row in &mut rows[column + 1..] {
            let factor = row[column] / pivot[column];
            for (entry, other) in row.iter_mut().zip(&pivot) {
                *entry -= factor * other;
            }
        }
    }
    determinant.abs() > 1e-9
}

/// Solves `y' = A y + g` and returns the number of families.
fn solved(rows: &[Vec<String>], right: &[String], random: &mut Random, points: usize) -> usize {
    with_ctx(|ctx| {
        equation(ctx, "p");
        let read = |row: &[String]| row.iter().map(|e| parse(ctx, e)).collect();
        let system = LinearSystem {
            x: parse(ctx, "x"),
            matrix: rows.iter().map(|row| read(row)).collect(),
            right: read(right),
            real: true,
        };
        let families = with_solver(ctx, |solver| {
            if rows.iter().flatten().any(|entry| entry.contains('x')) {
                variable_system::solve(solver, &system)
            } else {
                system::solve(solver, &system)
            }
        })?;
        let families = families.unwrap_or_else(|outcome| panic!("{rows:?}: {outcome:?}"));
        for family in &families {
            assert!(family.is_general);
            assert_eq!(family.constants.len(), rows.len());
            examine(ctx, &system, family, random, points);
        }
        Ok(families.len())
    })
}

fn right_side(random: &mut Random, n: usize) -> Vec<String> {
    (0..n)
        .map(|_| ["0", "0", "1", "x", "exp(x)"][random.below(5)].into())
        .collect()
}

fn constant_systems(seed: u64, count: usize, points: usize) {
    let mut random = Random(seed);
    for _ in 0..count {
        let n = if count == 1 { 2 } else { 2 + random.below(2) };
        let rows: Vec<Vec<String>> = constant_matrix(&mut random, n)
            .iter()
            .map(|row| row.iter().map(i64::to_string).collect())
            .collect();
        let right = right_side(&mut random, n);
        assert_eq!(solved(&rows, &right, &mut random, points), 1);
    }
}

/// `A = T' T⁻¹ + T D T⁻¹` with `T = (1, t; 0, 1)` or its transpose has the
/// solutions `T exp(∫ D)`.
fn variable_systems(seed: u64, count: usize, points: usize) {
    let mut random = Random(seed);
    for _ in 0..count {
        let m = [1, -1, 2][random.below(3)];
        let (t, slope) = [
            (format!("({m}*x)"), format!("({m})")),
            (format!("({m}*x^2)"), format!("({}*x)", 2 * m)),
            (format!("({m}/x)"), format!("(-({m})/x^2)")),
        ][random.below(3)]
        .clone();
        let mut rate = || {
            [
                format!("({m}/x)"),
                "a".into(),
                "1".into(),
                "(b/x)".into(),
                "(2*x)".into(),
            ][random.below(5)]
            .clone()
        };
        let (d, e) = (rate(), rate());
        let mut rows = vec![
            vec![d.clone(), format!("{slope} + {t}*({e} - {d})")],
            vec!["0".into(), e],
        ];
        if random.below(2) == 0 {
            rows.reverse();
            rows.iter_mut().for_each(|row| row.reverse());
        }
        let right = right_side(&mut random, 2);
        solved(&rows, &right, &mut random, points);
    }
}

#[test]
fn a_constant_system_is_solved() {
    constant_systems(1, 1, 1);
}

#[test]
#[ignore = "slow: 60 random systems"]
fn constant_systems_are_solved() {
    constant_systems(20, 60, 8);
}

#[test]
#[ignore = "slow: a system solved and put back"]
fn a_variable_system_is_solved() {
    variable_systems(3, 1, 2);
}

#[test]
#[ignore = "slow: 60 random systems"]
fn variable_systems_are_solved() {
    variable_systems(20, 60, 8);
}

/// The integral of the right side has one form for `a = 1` and another for
/// other values.
#[test]
#[ignore = "slow: a family for each case"]
fn a_right_side_keeps_the_cases_of_its_integral() {
    let read = |text: &str| -> Vec<String> { text.split(',').map(String::from).collect() };
    let rows = [read("a,0"), read("0,1")];
    let found = solved(&rows, &read("exp(x),0"), &mut Random(1), 4);
    assert!(found > 1);
}

//! A second way to decide conditions, written apart from the crate: signs on
//! one line over rational values of the other variables, by Sturm's theorem
//! on dense polynomials with rational coefficients. Only the arithmetic is
//! shared.

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;
use verin_real_inequalities::{Formula, Polynomial};

/// Coefficients from the constant on, without leading zeros.
type Dense = Vec<Rational>;

fn run() -> Run {
    Run::unlimited()
}

fn trim(mut p: Dense) -> Dense {
    while p.last().is_some_and(Rational::is_zero) {
        p.pop();
    }
    p
}

fn value(p: &Dense, at: &Rational) -> Rational {
    let run = run();
    p.iter().rev().fold(Rational::ZERO, |sum, coefficient| {
        sum.multiply(at, &run)
            .unwrap()
            .add(coefficient, &run)
            .unwrap()
    })
}

fn derivative(p: &Dense) -> Dense {
    let run = run();
    p.iter()
        .enumerate()
        .skip(1)
        .map(|(power, c)| {
            c.multiply(
                &Rational::from_integer(Integer::from_u64(power as u64)),
                &run,
            )
            .unwrap()
        })
        .collect()
}

fn divide(p: &Dense, by: &Dense) -> (Dense, Dense) {
    let run = run();
    let mut rest = p.clone();
    let mut quotient = vec![Rational::ZERO; (p.len() + 1).saturating_sub(by.len())];
    while rest.len() >= by.len() {
        let shift = rest.len() - by.len();
        let factor = rest[rest.len() - 1]
            .divide(&by[by.len() - 1], &run)
            .unwrap();
        for (index, c) in by.iter().enumerate() {
            rest[shift + index] = rest[shift + index]
                .subtract(&c.multiply(&factor, &run).unwrap(), &run)
                .unwrap();
        }
        quotient[shift] = factor;
        rest = trim(rest);
    }
    (quotient, rest)
}

/// Made monic, which keeps the numbers small.
fn common(p: &Dense, q: &Dense) -> Dense {
    let (mut p, mut q) = (p.clone(), q.clone());
    while !q.is_empty() {
        let rest = divide(&p, &q).1;
        p = q;
        q = rest;
    }
    let leading = p[p.len() - 1].clone();
    p.iter()
        .map(|c| c.divide(&leading, &run()).unwrap())
        .collect()
}

/// Distinct roots in the half-open interval from `low` (left out) to `high`.
fn count(p: &Dense, low: &Rational, high: &Rational) -> usize {
    let mut chain = vec![p.clone(), derivative(p)];
    while !chain[chain.len() - 1].is_empty() {
        let rest = divide(&chain[chain.len() - 2], &chain[chain.len() - 1]).1;
        chain.push(rest.iter().map(Rational::negate).collect());
    }
    let changes = |at: &Rational| {
        let signs: Vec<i32> = chain
            .iter()
            .map(|p| value(p, at).signum())
            .filter(|sign| *sign != 0)
            .collect();
        signs.windows(2).filter(|pair| pair[0] != pair[1]).count()
    };
    changes(low) - changes(high)
}

/// The sign of each polynomial in every cell of the line, from below: pieces
/// and the roots between them in turn.
fn cells(polynomials: &[Dense]) -> Vec<Vec<i32>> {
    let run = run();
    let half = Rational::new(Integer::ONE, Integer::from_i64(2), &run).unwrap();
    // The product of everything, without repeated roots.
    let mut product: Dense = vec![Rational::ONE];
    for p in polynomials.iter().filter(|p| p.len() > 1) {
        let new = divide(p, &common(p, &product)).0;
        let mut next = vec![Rational::ZERO; product.len() + new.len() - 1];
        for (i, a) in product.iter().enumerate() {
            for (j, b) in new.iter().enumerate() {
                next[i + j] = next[i + j]
                    .add(&a.multiply(b, &run).unwrap(), &run)
                    .unwrap();
            }
        }
        product = divide(&next, &common(&next, &derivative(&next))).0;
    }
    let leading = product[product.len() - 1].clone();
    let bound = product.iter().fold(Rational::ONE, |sum, c| {
        sum.add(&c.divide(&leading, &run).unwrap().abs(), &run)
            .unwrap()
    });
    let signs_at = |at: &Rational| polynomials.iter().map(|p| value(p, at).signum()).collect();
    let mut found = Vec::new();
    // Intervals from the left, each with the number of roots in it.
    let all = count(&product, &bound.negate(), &bound);
    let mut pending = vec![(bound.negate(), bound.clone(), all)];
    let mut isolated = Vec::new();
    while let Some((low, high, roots)) = pending.pop() {
        if roots == 0 {
            continue;
        }
        if roots == 1 {
            isolated.push((low, high));
            continue;
        }
        let middle = low.add(&high, &run).unwrap().multiply(&half, &run).unwrap();
        let left = count(&product, &low, &middle);
        pending.push((middle.clone(), high, roots - left));
        pending.push((low, middle, left));
    }
    for (low, high) in isolated {
        let (mut low, mut high) = (low, high);
        // The root lies in (low, high]; leave only it of every polynomial,
        // and have no root at the lower end.
        let signs: Vec<i32> = loop {
            let settled: Option<Vec<i32>> = polynomials
                .iter()
                .map(|p| {
                    if p.len() <= 1 {
                        return Some(value(p, &high).signum());
                    }
                    let shared = common(p, &product);
                    if count(&shared, &low, &high) > 0 {
                        return Some(0);
                    }
                    Some(value(p, &high).signum())
                })
                .collect();
            if value(&product, &low).signum() != 0
                && let Some(signs) = settled
            {
                break signs;
            }
            let middle = low.add(&high, &run).unwrap().multiply(&half, &run).unwrap();
            if count(&product, &low, &middle) == 1 {
                high = middle;
            } else {
                low = middle;
            }
        };
        found.push(signs_at(&low));
        found.push(signs);
    }
    found.push(signs_at(&bound));
    found
}

/// The polynomial on the line of `variable` at the given other values.
fn restrict(p: &Polynomial, variable: usize, point: &[Rational]) -> Dense {
    let run = run();
    let mut dense: Dense = Vec::new();
    for (monomial, coefficient) in p.terms() {
        let mut term = Rational::from_integer(coefficient.clone());
        for (index, &exponent) in monomial.exponents().iter().enumerate() {
            if index != variable {
                let power = point[index].power(i64::from(exponent), &run).unwrap();
                term = term.multiply(&power, &run).unwrap();
            }
        }
        let power = monomial.exponents()[variable] as usize;
        if dense.len() <= power {
            dense.resize(power + 1, Rational::ZERO);
        }
        dense[power] = dense[power].add(&term, &run).unwrap();
    }
    trim(dense)
}

/// The value of a polynomial, straight from its terms.
pub fn sign_at(p: &Polynomial, point: &[Rational]) -> i32 {
    let line = restrict(p, 0, point);
    value(&line, &point[0]).signum()
}

fn truth(formula: &Formula, signs: &mut impl Iterator<Item = i32>) -> bool {
    match formula {
        Formula::True => true,
        Formula::False => false,
        Formula::Atom(atom) => atom.signs().contains(signs.next().unwrap()),
        // Every part takes its signs, so none is skipped.
        Formula::All(parts) => {
            let mut all = true;
            for part in parts {
                all &= truth(part, signs);
            }
            all
        }
        Formula::Any(parts) => {
            let mut any = false;
            for part in parts {
                any |= truth(part, signs);
            }
            any
        }
    }
}

/// Whether `formula` holds at a rational point.
pub fn holds(formula: &Formula, point: &[Rational]) -> bool {
    let signs: Vec<i32> = formula
        .atoms()
        .iter()
        .map(|atom| sign_at(atom.polynomial(), point))
        .collect();
    truth(formula, &mut signs.into_iter())
}

/// The truth of `formula` in every cell of the line of `variable` through
/// `point`, from below: an open piece, a single value, an open piece, and so
/// on.
pub fn line(formula: &Formula, variable: usize, point: &[Rational]) -> Vec<bool> {
    let polynomials: Vec<Dense> = formula
        .atoms()
        .iter()
        .map(|atom| restrict(atom.polynomial(), variable, point))
        .collect();
    cells(&polynomials)
        .into_iter()
        .map(|signs| truth(formula, &mut signs.into_iter()))
        .collect()
}

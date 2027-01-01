//! Random conditions of the kinds that are hard for the methods: leading
//! coefficients that vanish, polynomials that vanish on a whole line, multiple
//! roots, curves that touch, isolated points, and variables that occur only
//! in some parts.

use verin_arithmetic::Integer;
use verin_execution::Run;
use verin_polynomials::{Monomial, MonomialOrder};
use verin_real_inequalities::{Formula, Polynomial, SignSet};

pub struct Random(u64);

impl Random {
    pub fn new(seed: u64) -> Random {
        Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x5851_f42d_4c95_7f2d)
    }

    /// A number below `bound` (splitmix64).
    pub fn below(&mut self, bound: u64) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        (z ^ (z >> 31)) % bound
    }

    fn integer(&mut self, size: i64) -> i64 {
        self.below(2 * size as u64 + 1) as i64 - size
    }
}

fn run() -> Run {
    Run::unlimited()
}

fn sparse(
    random: &mut Random,
    count: usize,
    variables: &[usize],
    terms: u64,
    degree: u32,
) -> Polynomial {
    let list = (0..=random.below(terms + 1))
        .map(|_| {
            let mut exponents = vec![0; count];
            let mut left = random.below(u64::from(degree) + 1);
            while left > 0 {
                exponents[variables[random.below(variables.len() as u64) as usize]] += 1;
                left -= 1;
            }
            (
                Monomial::new(exponents),
                Integer::from_i64(random.integer(3)),
            )
        })
        .collect();
    Polynomial::new(count, MonomialOrder::Lexicographic, list).unwrap()
}

fn times(a: &Polynomial, b: &Polynomial) -> Polynomial {
    a.multiply(b, &run()).unwrap()
}

/// A polynomial of degree two to four, `kind` by `kind`.
pub fn polynomial(random: &mut Random, count: usize) -> Polynomial {
    let all: Vec<usize> = (0..count).collect();
    let some: Vec<usize> = all
        .iter()
        .copied()
        .filter(|_| random.below(2) == 0)
        .collect();
    let some = if some.is_empty() { all.clone() } else { some };
    let constant = |random: &mut Random| sparse(random, count, &all, 0, 0);
    let small = |random: &mut Random, degree| sparse(random, count, &all, 2, degree);
    match random.below(9) {
        0 => sparse(random, count, &all, 3, 2),
        1 => sparse(random, count, &some, 2, 3),
        2 => sparse(random, count, &some, 3, 1),
        // A product, perhaps a square, perhaps moved off.
        3 => {
            let (a, b) = (small(random, 1), small(random, 1));
            times(&a, &b).add(&constant(random)).unwrap()
        }
        4 => {
            let a = small(random, 2);
            times(&a, &a)
        }
        // A sum of squares, minus a constant: isolated points, circles, and
        // nothing.
        5 => {
            let (a, b) = (small(random, 1), small(random, 1));
            times(&a, &a)
                .add(&times(&b, &b))
                .unwrap()
                .add(&constant(random))
                .unwrap()
        }
        // In the ideal of a point or a curve, so that all coefficients of
        // the last variable vanish there together.
        6 => {
            let (a, b) = (small(random, 1), small(random, 1));
            let (f, g) = (small(random, 1), small(random, 2));
            times(&a, &f).add(&times(&b, &g)).unwrap()
        }
        // Touching: a square next to a line.
        7 => {
            let (a, b) = (small(random, 1), small(random, 1));
            times(&a, &a).add(&b).unwrap()
        }
        // A leading coefficient that vanishes somewhere.
        _ => {
            let last = sparse(random, count, &all[count - 1..], 1, 2);
            let a = small(random, 1);
            times(&a, &last).add(&small(random, 1)).unwrap()
        }
    }
}

pub fn signs(random: &mut Random) -> SignSet {
    [
        SignSet::NEGATIVE,
        SignSet::NONPOSITIVE,
        SignSet::ZERO,
        SignSet::NONZERO,
        SignSet::NONNEGATIVE,
        SignSet::POSITIVE,
    ][random.below(6) as usize]
}

/// Up to `atoms` sign conditions joined by "and" and "or". Some polynomials
/// come again, moved by a constant or by another one.
pub fn formula(random: &mut Random, count: usize, atoms: u64) -> Formula {
    let size = 1 + random.below(atoms);
    let mut used: Vec<Polynomial> = Vec::new();
    let mut parts: Vec<Formula> = Vec::new();
    for _ in 0..size {
        let p = match used.last() {
            Some(last) if random.below(4) == 0 => {
                let shift = Polynomial::constant(
                    count,
                    MonomialOrder::Lexicographic,
                    Integer::from_i64(random.integer(1)),
                );
                last.add(&shift).unwrap()
            }
            _ => polynomial(random, count),
        };
        parts.push(Formula::sign(&p, signs(random), &run()).unwrap());
        used.push(p);
    }
    while parts.len() > 1 {
        let (a, b) = (parts.remove(0), parts.remove(0));
        parts.push(if random.below(3) == 0 {
            Formula::any(vec![a, b])
        } else {
            Formula::all(vec![a, b])
        });
    }
    parts.remove(0)
}

/// Conditions in `count` variables, three or more, whose polynomials vanish
/// identically on a line over a small integer point of the first two, and
/// others that tell the points of that line apart.
pub fn vanishing(random: &mut Random, count: usize) -> Formula {
    let linear = |variable: usize, value: i64| {
        let order = MonomialOrder::Lexicographic;
        let x = Polynomial::variable(count, order, variable).unwrap();
        x.subtract(&Polynomial::constant(
            count,
            order,
            Integer::from_i64(value),
        ))
        .unwrap()
    };
    let (a, b) = (linear(0, random.integer(1)), linear(1, random.integer(1)));
    let all: Vec<usize> = (0..count).collect();
    let mut parts = Vec::new();
    for _ in 0..1 + random.below(2) {
        let (f, g) = (
            sparse(random, count, &all, 2, 2),
            sparse(random, count, &all, 2, 2),
        );
        let (a, b) = match random.below(3) {
            0 => (a.clone(), b.clone()),
            1 => (times(&a, &a), b.clone()),
            _ => (times(&a, &a), times(&b, &b)),
        };
        let p = times(&a, &f).add(&times(&b, &g)).unwrap();
        parts.push(Formula::sign(&p, signs(random), &run()).unwrap());
    }
    for _ in 0..1 + random.below(2) {
        let p = if random.below(2) == 0 {
            sparse(random, count, &all[2..], 2, 3)
        } else {
            polynomial(random, count)
        };
        parts.push(Formula::sign(&p, signs(random), &run()).unwrap());
    }
    if random.below(3) == 0 {
        let last = parts.pop().unwrap_or(Formula::True);
        Formula::any(vec![Formula::all(parts), last])
    } else {
        Formula::all(parts)
    }
}

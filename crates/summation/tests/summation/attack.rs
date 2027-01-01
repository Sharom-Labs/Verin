//! Random sums with a known answer, each compared with its plain terms. The
//! seeds are fixed. One or a few cases of each kind run always, and many in
//! the slow tier.

use verin_summation::field::{ConstantField, Field, Fraction, integer_roots};
use verin_summation::infinite::hypergeometric::{Condition, Series, closed_form};
use verin_summation::polynomial::evaluate as evaluate_polynomial;
use verin_summation::product::finite_product;
use verin_summation::q_series::Base;
use verin_summation::q_series::telescoping::{Telescoper, telescoper, telescopes};
use verin_summation::reading::{Constant, Parameters, Reader};
use verin_summation::recurrence::initial_values::{Problem, Solution, solve};
use verin_summation::recurrence::{Recurrence, clear_denominators};
use verin_summation::shift::shift_fraction;
use verin_summation::sums::{
    Answer, Indefinite, Infinite, Requirement, indefinite_sum, infinite_sum,
};

use crate::engine::*;
use crate::evaluate::{Number, evaluate, exact, ratio};
use crate::support::{integers, parse, with_ctx, with_functions};

/// SplitMix64.
pub struct Random(pub u64);

impl Random {
    pub fn below(&mut self, limit: u64) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        (z ^ (z >> 31)) % limit
    }

    pub fn between(&mut self, low: i64, high: i64) -> i64 {
        low + self.below((high - low + 1) as u64) as i64
    }

    pub fn pick<'t>(&mut self, all: &[&'t str]) -> &'t str {
        all[self.below(all.len() as u64) as usize]
    }

    /// A number with the denominator 1, 2, or 3.
    fn root(&mut self, low: i64, high: i64) -> String {
        match self.below(4) {
            0 => format!("({}/2)", self.between(2 * low, 2 * high)),
            1 => format!("({}/3)", self.between(3 * low, 3 * high)),
            _ => format!("({})", self.between(low, high)),
        }
    }

    /// A rational function of `n`, with parameters if there are any.
    fn rational(&mut self, parameters: &[&str]) -> String {
        let mut text = self.pick(&["1", "2", "-3"]).to_owned();
        for (count, operation) in [(self.below(2), "*"), (1 + self.below(2), "/")] {
            for _ in 0..count {
                let root = if !parameters.is_empty() && self.below(2) == 0 {
                    self.pick(parameters).to_owned()
                } else {
                    self.root(-5, 4)
                };
                text += &format!("{operation}(n - {root})");
            }
        }
        if self.below(6) == 0 {
            text += "/(n^2 + 2)";
        }
        text
    }
}

/// `n`, an integer, as it is under a sum.
pub fn index(ctx: &Ctx<'_>) -> Expr {
    let options = SymbolOptions {
        domain: Some(parse(ctx, "Integers")),
        ..SymbolOptions::default()
    };
    ctx.symbol("n", options).unwrap()
}

fn at(n: Expr, index: i64, values: &[(Expr, Number)]) -> Vec<(Expr, Number)> {
    let mut all = values.to_vec();
    all.push((n, exact(index)));
    all
}

/// Whether the requirements hold.
fn holds(ctx: &Ctx<'_>, n: Expr, answer: &Answer, values: &[(Expr, Number)]) -> bool {
    let value = |e: Expr| evaluate(ctx, e, values);
    let pole = |x: &Number| matches!(x, Number::Exact(x) if x.is_integer() && x.signum() <= 0);
    answer.requirements.iter().all(|requirement| {
        Some(true)
            == match requirement {
                Requirement::Nonzero(e) => value(*e).map(|x| !x.is_zero()),
                Requirement::NoIntegerRoot { polynomial, from } => {
                    Some((*from..from + 40).all(|j| {
                        !evaluate(ctx, *polynomial, &at(n, j, values))
                            .unwrap()
                            .is_zero()
                    }))
                }
                Requirement::Hypothesis(Condition::PositiveRealPart(e)) => {
                    value(*e).map(|x| x.real() > 0.0)
                }
                Requirement::Hypothesis(Condition::NotNonpositiveInteger(e)) => {
                    value(*e).map(|x| !pole(&x))
                }
                Requirement::Hypothesis(Condition::InUnitDisk(e)) => {
                    value(*e).map(|x| x.real().abs() < 1.0)
                }
                other => panic!("not decided here: {other:?}"),
            }
    })
}

/// The empty range, one term, and a few more, for several values of the
/// parameters; and the first index without a term.
fn check_indefinite(text: &str, from: i64, parameters: &[&str], closed: bool) {
    with_ctx(|ctx| {
        let n = index(ctx);
        let summand = parse(ctx, text);
        let found = indefinite_sum(ctx, summand, n, from)?;
        let cases: &[(i64, i64)] = if parameters.is_empty() {
            &[(0, 0)]
        } else {
            &[(1, 2), (-3, 1), (0, 5), (7, -2)]
        };
        for (first, second) in cases {
            let values: Vec<(Expr, Number)> = parameters
                .iter()
                .zip([(*first, 2), (*second, 3)])
                .map(|(name, (a, b))| (parse(ctx, name), Number::Exact(ratio(a, b))))
                .collect();
            match &found {
                Indefinite::Value(answer) if holds(ctx, n, answer, &values) => {
                    let mut total = exact(0);
                    for j in from..from + 7 {
                        let here = at(n, j, &values);
                        let value = evaluate(ctx, answer.value, &here)
                            .unwrap_or_else(|| panic!("{text} from {from}: no value at {j}"));
                        let term = evaluate(ctx, summand, &here)
                            .unwrap_or_else(|| panic!("{text} from {from}: no term at {j}"));
                        // Exactly, or up to a part of the terms for floats.
                        assert!(
                            value.agrees(&total, term.real().abs()),
                            "{text} from {from} at {j}: {value:?} for {total:?}"
                        );
                        total = total.add(&term);
                    }
                }
                Indefinite::Value(_) => assert!(!parameters.is_empty(), "{text}"),
                Indefinite::Undefined { index } => {
                    for j in from..=*index {
                        let term = evaluate(ctx, summand, &at(n, j, &values));
                        // A parameter can have a pole of its own before.
                        if j == *index || parameters.is_empty() {
                            assert_eq!(term.is_none(), j == *index, "{text} at {j}");
                        }
                    }
                }
                Indefinite::NoTelescoper { .. } => assert!(!closed, "{text} is a difference"),
                Indefinite::Unsupported => {}
            }
        }
        Ok(())
    });
}

const PRODUCTS: &[&str] = &[
    "2^n",
    "(-1/3)^n",
    "factorial(n + 6)",
    "1/factorial(2*n + 11)",
    "3^n*factorial(2*n + 12)/factorial(n + 6)^2",
];

const SUMS: &[&str] = &[
    "sum(1/i, i, (1, n))",
    "sum(1/i, i, (1, n))^2",
    "sum(1/(2*i + 1), i, (0, n))",
    "sum((-1)^i/i, i, (1, n))",
];

#[derive(Clone, Copy)]
enum Kind {
    Rational,
    Parameters,
    Product,
    Nested,
}

/// A difference `G(n+1) - G(n)`, which then has a telescoper, and the term
/// `G(n)` itself, which mostly has none.
fn indefinite_case(kind: Kind, seed: u64) {
    let mut random = Random(seed);
    let names: &[&str] = match kind {
        Kind::Parameters => &["a", "b"],
        _ => &[],
    };
    let mut term = random.rational(names);
    let mut from = random.between(-5, 4);
    match kind {
        Kind::Rational | Kind::Parameters => {}
        Kind::Product => term = format!("{term}*{}", random.pick(PRODUCTS)),
        Kind::Nested => {
            term = format!("{term}*{}", random.pick(SUMS));
            from = random.between(1, 3);
        }
    }
    let next = term.replace("factorial", "F").replace('n', "(n + 1)");
    let next = next.replace('F', "factorial");
    check_indefinite(&format!("{next} - {term}"), from, names, true);
    check_indefinite(&term, from, names, false);
}

#[test]
fn a_rational_difference_sums_to_its_ends() {
    indefinite_case(Kind::Rational, 23);
}

#[test]
#[ignore = "slow: a formula at four pairs of parameters"]
fn a_difference_with_parameters_sums_to_its_ends() {
    check_indefinite("1/(n + a) - 1/(n + a + 1)", 0, &["a", "b"], true);
}

#[test]
fn a_product_sums_to_its_ends() {
    check_indefinite("(-1/3)^n*n", -2, &[], true);
}

#[test]
#[ignore = "slow: the formula at seven indices"]
fn a_nested_sum_sums_to_its_ends() {
    check_indefinite("-sum(1/i, i, (1, n))", 1, &[], true);
}

#[test]
#[ignore = "slow: hundreds of random sums"]
fn random_differences_sum_to_their_ends() {
    for seed in 0..120 {
        for kind in [
            Kind::Rational,
            Kind::Parameters,
            Kind::Product,
            Kind::Nested,
        ] {
            indefinite_case(kind, seed);
        }
    }
}

/// The limit of `values` at 1, 2, 4, … times one index, for an expansion in
/// `n^(-first-j)`.
fn extrapolated(mut values: Vec<f64>, first: f64) -> f64 {
    let mut exponent = first;
    while values.len() > 1 {
        let scale = exponent.exp2();
        values = values
            .windows(2)
            .map(|pair| (scale * pair[1] - pair[0]) / (scale - 1.0))
            .collect();
        exponent += 1.0;
    }
    values[0]
}

/// The value against the partial sums up to 16, 32, …, in exact arithmetic
/// for the terms.
fn infinite_case(alternating: bool, seed: u64) {
    let mut random = Random(seed);
    let factors = 2 + random.below(2);
    let mut text = random.pick(&["1", "2", "(n + 7)"]).to_owned();
    let mut degree = if text.starts_with('(') { -1.0 } else { 0.0 };
    for _ in 0..factors + u64::from(degree < 0.0) {
        text += &format!("/(n - {})", random.root(-5, 2));
        degree += 1.0;
    }
    if alternating {
        text += "*(-1)^n";
    }
    let from = random.between(-3, 4);
    with_ctx(|ctx| {
        let n = index(ctx);
        let summand = parse(ctx, &text);
        match infinite_sum(ctx, summand, n, from)? {
            Infinite::Value(answer) => {
                assert!(answer.requirements.is_empty(), "{text}");
                let value = evaluate(ctx, answer.value, &[]).unwrap().real();
                let mut partial = Vec::new();
                let (mut total, mut j) = (0.0, from);
                for size in [16, 32, 64, 128, 256] {
                    while j < from + size {
                        total += evaluate(ctx, summand, &at(n, j, &[])).unwrap().real();
                        j += 1;
                    }
                    partial.push(total);
                }
                let limit = extrapolated(partial, if alternating { degree } else { degree - 1.0 });
                assert!(
                    (value - limit).abs() < 2e-5 * limit.abs().max(1.0),
                    "{text} from {from}: {value} for {limit}"
                );
            }
            Infinite::Undefined { index } => {
                for j in from..=index {
                    let term = evaluate(ctx, summand, &at(n, j, &[]));
                    assert_eq!(term.is_none(), j == index, "{text} at {j}");
                }
            }
            other => panic!("{text} from {from}: {other:?}"),
        }
        Ok(())
    });
}

fn check_infinite(text: &str, from: i64, expected: f64) {
    with_ctx(|ctx| {
        let n = index(ctx);
        let found = infinite_sum(ctx, parse(ctx, text), n, from)?;
        let Infinite::Value(answer) = found else {
            panic!("no value for {text}");
        };
        let value = evaluate(ctx, answer.value, &[]).unwrap().real();
        assert!((value - expected).abs() < 1e-9, "{text}: {value}");
        Ok(())
    });
}

/// The sum as it was added up elsewhere.
#[test]
fn a_rational_series_has_its_value() {
    check_infinite("1/((n - 1/2)*(n + 3))", 1, 0.919_893_626_986);
}

#[test]
fn an_alternating_series_has_its_value() {
    check_infinite("(-1)^n/(n + 1/2)", 0, std::f64::consts::FRAC_PI_2);
}

#[test]
#[ignore = "slow: hundreds of partial sums"]
fn random_series_agree_with_their_partial_sums() {
    for seed in 0..150 {
        infinite_case(false, seed);
        infinite_case(true, seed);
    }
}

/// A recurrence of order two built from two solutions with given quotients,
/// as the determinant of their values, and the sequence with random first
/// values.
fn recurrence_case(seed: u64) {
    const STEPS: &[&str] = &[
        "2",
        "-1",
        "n + 1",
        "3*(n + 2)",
        "(n + 2)/(n + 1)",
        "(n + 4)/2",
        "(2*n + 1)/(n + 3)",
        "-(n + 1)/(n + 5)",
    ];
    let mut random = Random(seed);
    let first = random.below(STEPS.len() as u64) as usize;
    let other = (first + 1 + random.below(STEPS.len() as u64 - 1) as usize) % STEPS.len();
    with_functions(&[], |f, read| {
        let k = f.constants;
        let (p, q) = (read(STEPS[first]), read(STEPS[other]));
        let second = |step: &Fraction<Constant>| f.multiply(step, &shift_fraction(f, step, 1)?);
        // | 1 p p₂ ; 1 q q₂ |
        let coefficients = [
            f.subtract(
                &f.multiply(&p, &second(&q)?)?,
                &f.multiply(&q, &second(&p)?)?,
            )?,
            f.subtract(&second(&p)?, &second(&q)?)?,
            f.subtract(&q, &p)?,
        ];
        let (coefficients, _) = clear_denominators(f, &coefficients)?;
        let recurrence = Recurrence::new(coefficients)?;
        let singular = integer_roots(k, recurrence.leading())?
            .last()
            .map_or(0, |last| last + 1);
        let from = singular.max(0);
        let values = integers(k, &[random.between(-3, 3), random.between(1, 4)]);
        let problem = Problem::homogeneous(recurrence.clone(), from, values.clone());
        let Solution::Unique {
            values: before,
            sequence,
        } = solve(k, &problem)?
        else {
            panic!("no solution from {} and {}", STEPS[first], STEPS[other]);
        };
        let mut all = before;
        all.extend(sequence.values(k, 9)?);
        assert_eq!(all[..2], values);
        for (start, window) in all.windows(3).enumerate() {
            let at = k.integer(from + start as i64)?;
            let mut total = k.zero();
            for (a, value) in recurrence.coefficients().iter().zip(window) {
                let part = k.multiply(&evaluate_polynomial(k, a, &at)?, value)?;
                total = k.add(&total, &part)?;
            }
            assert!(k.is_zero(&total), "seed {seed} at {start}");
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: many recurrences of order two"]
fn random_recurrences_with_known_solutions_are_solved() {
    for seed in 0..100 {
        recurrence_case(seed);
    }
}

/// The summand `ρ(x) y(q x) - y(x)` has a q-telescoper.
fn q_case(seed: u64) {
    let mut random = Random(seed);
    let factor = |random: &mut Random| {
        random
            .pick(&["(1 - n)", "(1 - n*q)", "(1 + n*q^2)", "(1 - 3*n)", "1", "n"])
            .to_owned()
    };
    let parts = [(); 3].map(|()| factor(&mut random));
    let y = format!("{}/(1 + 5*n)", factor(&mut random));
    with_functions(&["q"], |f, read| {
        let base = Base::new(f, 0)?;
        let [a, b, c] = parts.map(|part| read(&part));
        let (ratio, y) = (f.divide(&f.multiply(&a, &b)?, &c)?, read(&y));
        let g = f.subtract(&f.multiply(&ratio, &base.dilate_fraction(&y, 1)?)?, &y)?;
        let Telescoper::Found(found) = telescoper(&base, &ratio, &g)? else {
            panic!("a difference has no telescoper: {seed}");
        };
        assert!(telescopes(
            &base,
            &ratio,
            &[g],
            &found,
            &[f.constants.one()]
        )?);
        Ok(())
    });
}

#[test]
#[ignore = "slow: a cheaper one is in the tests of q-series"]
fn a_q_difference_has_a_telescoper() {
    q_case(2);
}

#[test]
#[ignore = "slow: many q-differences"]
fn random_q_differences_have_telescopers() {
    for seed in 0..150 {
        q_case(seed);
    }
}

/// The theorems at numbers, where the series converges fast enough to be
/// added up: inside the disk, or with a large excess at 1.
fn theorem_case(seed: u64) {
    let mut random = Random(seed);
    let quarter = |random: &mut Random, low: i64, high: i64| ratio(random.between(low, high), 4);
    let run = Run::unlimited();
    let sum = |terms: &[&Rational]| {
        terms
            .iter()
            .fold(ratio(0, 1), |total, term| total.add(term, &run).unwrap())
    };
    let (one, half) = (ratio(1, 1), ratio(1, 2));
    let a = quarter(&mut random, -7, 7);
    let b = quarter(&mut random, -15, 1);
    let c = quarter(&mut random, -23, -11);
    let theorem = random.below(5);
    let (upper, lower, argument) = match theorem {
        0 => (vec![a.clone(), b.clone()], vec![ratio(21, 4)], one),
        1 => {
            let last = sum(&[&a, &b, &one]).multiply(&half, &run).unwrap();
            (vec![a, b], vec![last], half)
        }
        2 => (
            vec![a.clone(), sum(&[&one, &a.negate()])],
            vec![ratio(random.between(1, 9), 4)],
            half,
        ),
        3 => {
            let lower = vec![sum(&[&one, &a, &b.negate()]), sum(&[&one, &a, &c.negate()])];
            (vec![a, b, c], lower, one)
        }
        _ => {
            let c = c.negate();
            let e = quarter(&mut random, 1, 9);
            let other = sum(&[&one, &c, &c, &e.negate()]);
            let first = sum(&[&one, &a.negate()]);
            (vec![a, first, c], vec![e, other], one)
        }
    };
    with_functions(&[], |f, _| {
        let k = f.constants;
        let constants =
            |values: &[Rational]| values.iter().map(|v| k.rational(v)).collect::<Vec<_>>();
        let series = Series {
            upper: constants(&upper),
            lower: constants(&lower),
            argument: k.rational(&argument),
        };
        // A hypothesis can fail for these numbers.
        let Some(closed) = closed_form(k, &series)? else {
            return Ok(());
        };
        assert!(closed.conditions.is_empty());
        let n = parse(k.ctx, "n");
        let found = Parameters::default();
        let written = Reader::new(f, n, &found).series_value(&closed.value)?;
        let value = evaluate(k.ctx, written.unwrap(), &[]).unwrap().real();
        let real = |v: &Rational| Number::Exact(v.clone()).real();
        let (upper, lower): (Vec<f64>, Vec<f64>) = (
            upper.iter().map(real).collect(),
            lower.iter().map(real).collect(),
        );
        let excess = lower.iter().sum::<f64>() - upper.iter().sum::<f64>();
        let (mut term, mut total, mut partial) = (1.0, 0.0, Vec::new());
        for j in 0..512 {
            if [16, 32, 64, 128, 256].contains(&j) {
                partial.push(total);
            }
            total += term;
            let step = f64::from(j);
            term *= upper.iter().map(|a| a + step).product::<f64>() * real(&argument);
            term /= lower.iter().map(|b| b + step).product::<f64>() * (step + 1.0);
        }
        let limit = if real(&argument) < 1.0 {
            total
        } else {
            extrapolated(partial, excess)
        };
        assert!(
            (value - limit).abs() < 1e-5 * limit.abs().max(1.0),
            "{:?} {upper:?} {lower:?}: {value} for {limit}",
            closed.theorem
        );
        Ok(())
    });
}

#[test]
fn a_theorem_agrees_with_its_series() {
    theorem_case(132);
}

#[test]
#[ignore = "slow: many hypergeometric series"]
fn random_series_agree_with_their_theorems() {
    for seed in 0..400 {
        theorem_case(seed);
    }
}

/// A product across its zeros and poles, against its factors one by one.
fn product_case(seed: u64) {
    let mut random = Random(seed);
    let above = [random.root(-5, 5), random.root(-5, 5)];
    let below = [random.root(-5, 5), random.root(-5, 5)];
    let from = random.between(-4, 2);
    with_functions(&[], |f, read| {
        let k = f.constants;
        let factor = |roots: &[String; 2]| {
            let [a, b] = roots.each_ref().map(|root| read(&format!("n - {root}")));
            f.multiply(&a, &b)
        };
        let (top, bottom) = (factor(&above)?, factor(&below)?);
        // A pole stays one where it cancels.
        let poles = integer_roots(k, &bottom.numerator)?;
        let found = finite_product(f, &f.divide(&top, &bottom)?, &poles, from)?;
        let n = parse(k.ctx, "n");
        let parameters = Parameters::default();
        let value = Reader::new(f, n, &parameters)
            .gamma_quotient(&found.value)?
            .unwrap();
        let mut total = exact(1);
        for j in from..from + 11 {
            if found.valid_to.is_none_or(|last| j <= last) {
                let value = evaluate(k.ctx, value, &at(n, j, &[])).unwrap();
                assert!(
                    value.agrees(&total, 0.0),
                    "{above:?} {below:?} from {from} at {j}"
                );
            }
            let here = k.integer(j)?;
            let (x, y) = (
                evaluate_polynomial(k, &top.numerator, &here)?,
                evaluate_polynomial(k, &bottom.numerator, &here)?,
            );
            if k.is_zero(&y) {
                assert_eq!(found.undefined_at, Some(j));
                return Ok(());
            }
            let x = k.rational_value(&k.divide(&x, &y)?).unwrap();
            if x.is_zero() && !total.is_zero() {
                assert_eq!(found.zero_at, Some(j));
            }
            total = total.multiply(&Number::Exact(x));
        }
        Ok(())
    });
}

#[test]
fn a_product_agrees_with_its_factors() {
    product_case(6);
}

#[test]
#[ignore = "slow: many products"]
fn random_products_agree_with_their_factors() {
    for seed in 0..300 {
        product_case(seed);
    }
}

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;
use verin_polynomials::{Monomial, MonomialOrder};
use verin_real_inequalities::{
    Always, Existence, Formula, Limits, Outcome, Polynomial, Reason, Refutation, SignSet,
    Verification, Witness, always, sometimes,
};

pub const LESS: SignSet = SignSet::NEGATIVE;
pub const AT_MOST: SignSet = SignSet::NONPOSITIVE;
pub const EQUAL: SignSet = SignSet::ZERO;
pub const UNEQUAL: SignSet = SignSet::NONZERO;
pub const AT_LEAST: SignSet = SignSet::NONNEGATIVE;
pub const GREATER: SignSet = SignSet::POSITIVE;

pub fn run() -> Run {
    Run::unlimited()
}

pub fn rational(numerator: i64, denominator: i64) -> Rational {
    Rational::new(
        Integer::from_i64(numerator),
        Integer::from_i64(denominator),
        &run(),
    )
    .unwrap()
}

/// The sum of `coefficient * x_0^e_0 * x_1^e_1 * ...`.
pub fn polynomial<const N: usize>(terms: &[(i64, [u32; N])]) -> Polynomial {
    let terms = terms
        .iter()
        .map(|(coefficient, exponents)| {
            (
                Monomial::from_slice(exponents),
                Integer::from_i64(*coefficient),
            )
        })
        .collect();
    Polynomial::new(N, MonomialOrder::Lexicographic, terms).unwrap()
}

/// The condition that the polynomial with these terms compares so to zero.
pub fn is<const N: usize>(terms: &[(i64, [u32; N])], signs: SignSet) -> Formula {
    Formula::sign(&polynomial(terms), signs, &run()).unwrap()
}

pub fn done<T: std::fmt::Debug>(outcome: Outcome<T>) -> T {
    match outcome {
        Outcome::Done(value) => value,
        Outcome::Undecided(limit) => panic!("undecided: {limit}"),
    }
}

fn exists(formula: &Formula, count: usize) -> Existence {
    done(sometimes(formula, count, &Limits::default(), &run()).unwrap())
}

/// A solution, which is checked.
pub fn solution(formula: &Formula, count: usize) -> Witness {
    match exists(formula, count) {
        Existence::Possible(witness) => {
            assert!(done(
                witness.check(formula, &Limits::default(), &run()).unwrap()
            ));
            witness
        }
        Existence::Impossible(reason) => panic!("no solution: {reason:?}"),
    }
}

/// A refutation, which passes its check and claims no more than that.
pub fn refutation(formula: &Formula, count: usize) -> Refutation {
    match exists(formula, count) {
        Existence::Impossible(refutation) => {
            let checked = refutation
                .check(formula, count, &Limits::default(), &run())
                .unwrap();
            let wanted = match refutation.reason() {
                // Used equations are put in by the code of the search.
                Reason::Evident | Reason::Linear(_) => {
                    [Verification::Valid, Verification::Repeated]
                }
                Reason::Decomposition => [Verification::NotCheckable; 2],
                _ => [Verification::Repeated; 2],
            };
            assert!(wanted.contains(&done(checked)), "{refutation:?}");
            refutation
        }
        Existence::Possible(witness) => panic!("a solution: {witness:?}"),
    }
}

pub fn holds_always(formula: &Formula, count: usize) -> bool {
    matches!(
        done(always(formula, count, &Limits::default(), &run()).unwrap()),
        Always::Holds(_)
    )
}

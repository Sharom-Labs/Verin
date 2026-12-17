//! Properties: for random linear systems and polynomials, every solution
//! substitutes back (the checker raises `ClaimRefuted` otherwise), and a
//! polynomial's solutions are as many as its distinct roots.
use crate::engine::EvidenceLevel;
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
        let level = evidence(&[], &system, &unknowns);
        assert_eq!(level, EvidenceLevel::CedarProved, "{system}");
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
                EvidenceLevel::CedarProved | EvidenceLevel::NumericallyChecked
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
        let level = evidence(&[("x", "Reals")], &polynomial, "x");
        assert!(
            matches!(
                level,
                EvidenceLevel::CedarProved | EvidenceLevel::NumericallyChecked
            ),
            "{polynomial}: {level:?}"
        );
    }
}

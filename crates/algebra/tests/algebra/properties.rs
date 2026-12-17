//! Property tests over pseudo-random polynomials (deterministic seeds).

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

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    /// A polynomial in `x`, `y` as text: up to four terms, small coefficients.
    fn polynomial(&mut self, variables: &[&str]) -> String {
        let terms = 1 + self.below(4);
        let mut parts = Vec::new();
        for _ in 0..terms {
            let coefficient = self.below(7) as i64 - 3;
            let mut term = format!("({coefficient})");
            for variable in variables {
                term.push_str(&format!("*{variable}**{}", self.below(3)));
            }
            parts.push(term);
        }
        parts.push(format!("{}", 1 + self.below(3)));
        parts.join(" + ")
    }
}

#[test]
#[ignore = "slow: property test over many random products"]
fn expanding_then_factoring_multiplies_back() {
    let mut random = Random(0x5eed_1234);
    with_plain_ctx(|ctx| {
        for _ in 0..60 {
            let text_a = random.polynomial(&["x"]);
            let text_b = random.polynomial(&["x", "y"]);
            let product = parse(ctx, &format!("({text_a})*({text_b})"));
            let expanded = expand(ctx, product)?;
            let factored = factor(ctx, expanded)?;
            assert_eq!(expand(ctx, factored)?, expanded, "{text_a} times {text_b}");
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: property test over many random rational functions"]
fn cancel_agrees_with_the_input_wherever_it_is_defined() {
    let mut random = Random(0x0dd_ba11);
    with_plain_ctx(|ctx| {
        for _ in 0..40 {
            let common = random.polynomial(&["x"]);
            let top = random.polynomial(&["x"]);
            let bottom = random.polynomial(&["x"]);
            let input = format!("(({common})*({top}))/(({common})*({bottom}))");
            let parsed = cedar_api::ParsingOperations::parse(ctx, &input, Default::default());
            let Ok(result) = parsed.and_then(|e| cancel(ctx, e)) else {
                continue;
            };
            let result = text(ctx, result);
            let (value, guards) = match result.split_once("  (") {
                Some((value, guards)) => (value, guards.trim_end_matches(')')),
                None => (result.as_str(), ""),
            };
            for point in -4..=4 {
                let at = |source: &str| {
                    let text = source.replace('x', &format!("({point})"));
                    let options = cedar_api::ParseOptions::default();
                    cedar_api::ParsingOperations::parse(ctx, &text, options).ok()
                };
                // Guards `a ≠ b` with numbers on both sides: false when equal.
                let defined = guards
                    .split(", ")
                    .filter(|guard| !guard.is_empty())
                    .all(|guard| {
                        let (left, right) = guard.split_once(" ≠ ").unwrap();
                        at(left) != at(right)
                    });
                let actual = if defined { at(value) } else { None };
                assert_eq!(at(&input), actual, "{input} and {result} at x = {point}");
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: property test over many random polynomials"]
fn expansion_round_trips() {
    let mut random = Random(0xfeed);
    with_plain_ctx(|ctx| {
        for _ in 0..80 {
            let polynomial = parse(ctx, &random.polynomial(&["x", "y", "z"]));
            let expanded = expand(ctx, polynomial)?;
            assert_eq!(expand(ctx, expanded)?, expanded);
            let printed = text(ctx, expanded);
            assert_eq!(expand(ctx, parse(ctx, &printed))?, expanded, "{printed}");
        }
        Ok(())
    });
}

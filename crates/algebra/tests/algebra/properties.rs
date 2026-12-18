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
            let parsed = verin_api::ParsingOperations::parse(ctx, &input, Default::default());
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
                    let options = verin_api::ParseOptions::default();
                    verin_api::ParsingOperations::parse(ctx, &text, options).ok()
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

impl Random {
    /// A nested expression as text: sums, products, and small powers of
    /// `leaves` and integers.
    fn nested(&mut self, leaves: &[&str], depth: u32) -> String {
        if depth == 0 || self.below(4) == 0 {
            return match self.below(3) {
                0 => format!("({})", self.below(9) as i64 - 4),
                _ => leaves[self.below(leaves.len() as u64) as usize].to_string(),
            };
        }
        let parts: Vec<String> = (0..2 + self.below(2))
            .map(|_| self.nested(leaves, depth - 1))
            .collect();
        match self.below(3) {
            0 => format!("({})", parts.join(" + ")),
            1 => format!("({})", parts.join("*")),
            _ => format!("({})**{}", parts.join(" - "), 1 + self.below(3)),
        }
    }
}

/// Reading over the integers (every number an integer) and over the
/// rationals (a fraction present) give the same polynomial: `expand(e)`
/// against `3 * expand(e / 3)`, expanded again. Also checked at points
/// against the unexpanded input.
#[test]
#[ignore = "slow: property test over many random nested expressions"]
fn integer_and_rational_readings_agree() {
    let mut random = Random(0x1e_ad_e5);
    let mut sums = 0;
    with_plain_ctx(|ctx| {
        for round in 0..60 {
            let leaves: &[&str] = if round % 3 == 2 {
                &["x", "y", "sin(x)", "x**(1/2)"]
            } else {
                &["x", "y", "z"]
            };
            let input = random.nested(leaves, 3);
            let e = parse(ctx, &input);
            let direct = expand(ctx, e)?;
            let thirds = expand(ctx, parse(ctx, &format!("({input})/3")))?;
            let tripled = ctx.multiply(parse(ctx, "3"), thirds)?;
            assert_eq!(expand(ctx, tripled)?, direct, "{input}");
            sums += usize::from(text(ctx, direct).matches(" + ").count() >= 2);
            if round % 3 != 2 {
                // At points: the input and its expansion (printed, which
                // parses back) are the same number.
                let printed = text(ctx, direct);
                for (x, y, z) in [(2, -1, 3), (-3, 5, 1)] {
                    let at = |source: &str| {
                        let text = source
                            .replace('x', &format!("({x})"))
                            .replace('y', &format!("({y})"))
                            .replace('z', &format!("({z})"));
                        parse(ctx, &text)
                    };
                    assert_eq!(at(&input), at(&printed), "{input} = {printed}");
                }
            }
        }
        Ok(())
    });
    // Most inputs expand to sums of several terms.
    assert!(sums >= 30, "only {sums} of 60 expansions were long sums");
}

/// Pseudo-remainders read over the integers and over the rationals agree:
/// `prem(f, g) = 3 * prem(f / 3, g)` (the remainder is linear in `f`).
#[test]
#[ignore = "slow: property test over many random nested expressions"]
fn pseudo_remainders_read_both_ways_agree() {
    use verin_api::{AlgebraOperations, PseudoRemainderOptions};
    let mut random = Random(0x9e_a1);
    with_plain_ctx(|ctx| {
        let x = parse(ctx, "x");
        let mut compared = 0;
        for _ in 0..40 {
            let f = random.nested(&["x", "y", "z"], 3);
            let g = random.nested(&["x", "y"], 2);
            let options = PseudoRemainderOptions::default;
            let Ok(direct) = ctx.pseudo_remainder(parse(ctx, &f), parse(ctx, &g), x, options())
            else {
                continue;
            };
            let thirds = parse(ctx, &format!("({f})/3"));
            let scaled = ctx.pseudo_remainder(thirds, parse(ctx, &g), x, options())?;
            let tripled = expand(ctx, ctx.multiply(parse(ctx, "3"), scaled)?)?;
            assert_eq!(tripled, direct, "prem({f}, {g})");
            compared += 1;
        }
        assert!(
            compared >= 20,
            "only {compared} of 40 pairs had a remainder"
        );
        Ok(())
    });
}

#[test]
#[ignore = "slow: seeded polynomial homomorphisms"]
fn conversion_and_evaluation_preserve_products_and_sums() {
    use verin_api::AlgebraOperations;
    use verin_kernel::Integer;
    let mut random = Random(0x1218121);
    with_plain_ctx(|ctx| {
        let q = ctx.construct(ctx.registry().function("Rationals").unwrap(), &[])?;
        let pair = ctx.polynomial_ring("x", q, Default::default())?;
        let import = |e| ctx.polynomial_ring_apply(pair[0], e, Default::default());
        for _ in 0..25 {
            let a = parse(ctx, &random.polynomial(&["x"]));
            let b = parse(ctx, &random.polynomial(&["x"]));
            let point = ctx.integer(Integer::from_i64(random.below(11) as i64 - 5))?;
            let eval = |p| ctx.polynomial_ring_evaluate(p, point, Default::default());
            let (u, v) = (import(a)?, import(b)?);
            assert_eq!(import(ctx.multiply(a, b)?)?, ctx.multiply(u, v)?);
            assert_eq!(eval(import(ctx.add(a, b)?)?)?, ctx.add(eval(u)?, eval(v)?)?);
            assert_eq!(
                eval(ctx.multiply(u, v)?)?,
                ctx.multiply(eval(u)?, eval(v)?)?
            );
        }
        Ok(())
    });
}

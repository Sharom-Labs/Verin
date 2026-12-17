//! Property tests over pseudo-random expressions (deterministic seeds):
//! linearity, the product rule, the chain rule against composition,
//! derivatives of antiderivatives of polynomials, and commuting mixed
//! partials. Equalities that are not structural are decided by the
//! checker at sample points, which refutes any disagreement.

use cedar::*;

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

    /// An expression in `variables` that is defined somewhere (no `0**-1`).
    fn defined(&mut self, ctx: &Ctx<'_>, variables: &[&str], depth: u32) -> String {
        loop {
            let text = self.expression(variables, depth);
            if ctx.parse(&text, ParseOptions::default()).is_ok() {
                return text;
            }
        }
    }

    /// An expression in `variables` as text, of nesting depth at most `depth`.
    fn expression(&mut self, variables: &[&str], depth: u32) -> String {
        if depth == 0 || self.below(4) == 0 {
            return match self.below(3) {
                0 => format!("{}", self.below(5) as i64 - 2),
                _ => variables[self.below(variables.len() as u64) as usize].to_string(),
            };
        }
        let a = self.expression(variables, depth - 1);
        match self.below(9) {
            0 | 1 => format!("({a}) + ({})", self.expression(variables, depth - 1)),
            2 | 3 => format!("({a})*({})", self.expression(variables, depth - 1)),
            4 => format!("({a})**{}", self.below(4) as i64 - 1),
            5 => format!("sin({a})"),
            6 => format!("exp({a})"),
            7 => format!("cos({a})"),
            _ => format!("sqrt(({a})**2 + 1)"),
        }
    }
}

fn d(ctx: &Ctx<'_>, e: Expr, variable: &str) -> Expr {
    derivative_of(ctx, e, variable, 1).unwrap()
}

/// `a = b`: structurally, or confirmed by the checker (never refuted).
fn assert_same(ctx: &Ctx<'_>, a: Expr, b: Expr, what: &str) -> bool {
    if a == b {
        return true;
    }
    let claim = ctx
        .construct_builtin(BuiltinFunction::Equal, &[a, b])
        .unwrap();
    match cedar_checking::check_claim(ctx, claim) {
        Ok(level) => {
            level == EvidenceLevel::NumericallyChecked || level == EvidenceLevel::CedarProved
        }
        Err(error) => panic!("{what}: {} vs {}: {error:?}", text(ctx, a), text(ctx, b)),
    }
}

/// Runs `property` on `count` random cases; most must be confirmed (some
/// may be inconclusive where too few points are defined).
fn holds_for(seed: u64, count: usize, mut property: impl FnMut(&Ctx<'_>, &mut Random) -> bool) {
    let mut random = Random(seed);
    let confirmed =
        with_plain_ctx(|ctx| Ok((0..count).filter(|_| property(ctx, &mut random)).count()));
    assert!(
        confirmed * 4 >= count * 3,
        "{confirmed} of {count} confirmed"
    );
}

#[test]
#[ignore = "slow: property test over random expressions"]
fn differentiation_is_linear() {
    holds_for(0x5eed_0001, 30, |ctx, random| {
        let (f, g) = (
            random.defined(ctx, &["x", "y"], 3),
            random.defined(ctx, &["x", "y"], 3),
        );
        let combined = parse(ctx, &format!("2*({f}) - 3*({g})"));
        let (f, g) = (parse(ctx, &f), parse(ctx, &g));
        let left = d(ctx, combined, "x");
        let (two, three) = (parse(ctx, "2"), parse(ctx, "-3"));
        let right = ctx
            .add(
                ctx.multiply(two, d(ctx, f, "x")).unwrap(),
                ctx.multiply(three, d(ctx, g, "x")).unwrap(),
            )
            .unwrap();
        assert_same(ctx, left, right, "linearity")
    });
}

#[test]
#[ignore = "slow: property test over random expressions"]
fn products_follow_the_product_rule() {
    holds_for(0x5eed_0002, 30, |ctx, random| {
        let (f, g) = (
            random.defined(ctx, &["x"], 3),
            random.defined(ctx, &["x"], 3),
        );
        let product = parse(ctx, &format!("({f})*({g})"));
        let (f, g) = (parse(ctx, &f), parse(ctx, &g));
        let left = d(ctx, product, "x");
        let first = ctx.multiply(d(ctx, f, "x"), g).unwrap();
        let second = ctx.multiply(f, d(ctx, g, "x")).unwrap();
        assert_same(ctx, left, ctx.add(first, second).unwrap(), "product rule")
    });
}

#[test]
#[ignore = "slow: property test over random expressions"]
fn compositions_follow_the_chain_rule() {
    holds_for(0x5eed_0003, 30, |ctx, random| {
        let outer = random.defined(ctx, &["u"], 3);
        let inner = random.defined(ctx, &["x"], 2);
        let Ok(composed) = ctx.parse(
            &outer.replace('u', &format!("({inner})")),
            ParseOptions::default(),
        ) else {
            return true;
        };
        let (outer, inner) = (parse(ctx, &outer), parse(ctx, &inner));
        let left = d(ctx, composed, "x");
        let rule = ctx
            .rule(parse(ctx, "u"), inner, RuleOptions::default())
            .unwrap();
        let outer_derivative = ctx
            .force(
                ctx.replace_matching(
                    d(ctx, outer, "u"),
                    &[rule],
                    ReplaceMatchingOptions::default(),
                )
                .unwrap(),
            )
            .unwrap();
        let right = ctx.multiply(outer_derivative, d(ctx, inner, "x")).unwrap();
        assert_same(ctx, left, right, "chain rule")
    });
}

#[test]
#[ignore = "slow: property test over random polynomials"]
fn antiderivatives_of_polynomials_differentiate_back() {
    let mut random = Random(0x5eed_0004);
    with_plain_ctx(|ctx| {
        for _ in 0..40 {
            let degree = random.below(8);
            let mut polynomial = Vec::new();
            let mut antiderivative = Vec::new();
            for k in 0..=degree {
                let c = random.below(11) as i64 - 5;
                polynomial.push(format!("({c})*x**{k}"));
                antiderivative.push(format!("({c})/{}*x**{}", k + 1, k + 1));
            }
            let p = parse(ctx, &polynomial.join(" + "));
            let integral = parse(ctx, &format!("{} + y", antiderivative.join(" + ")));
            assert_eq!(d(ctx, integral, "x"), p, "{}", polynomial.join(" + "));
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: property test over random expressions"]
fn mixed_partials_commute() {
    holds_for(0x5eed_0005, 30, |ctx, random| {
        let f = parse(ctx, &random.defined(ctx, &["x", "y"], 4));
        let left = d(ctx, d(ctx, f, "y"), "x");
        let right = d(ctx, d(ctx, f, "x"), "y");
        assert_same(ctx, left, right, "mixed partials")
    });
}

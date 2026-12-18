//! Property: for random rational functions, the derivative of the result
//! is the integrand (the `integrate` checker raises `ClaimRefuted`
//! otherwise; the symbolic derivative uses engine dispatch).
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

    fn polynomial(&mut self, degree: usize) -> String {
        let terms: Vec<String> = (0..=degree)
            .map(|power| format!("({})*x**{power}", self.small()))
            .collect();
        terms.join(" + ")
    }

    /// A product of linear and quadratic factors, some repeated.
    fn denominator(&mut self) -> String {
        let count = 1 + self.next() % 3;
        let mut factors = Vec::new();
        for _ in 0..count {
            let factor = if self.next().is_multiple_of(2) {
                format!("(x + ({}))", self.small())
            } else {
                format!("(x**2 + ({})*x + ({}))", self.small(), 1 + self.next() % 4)
            };
            let power = 1 + self.next() % 2;
            factors.push(format!("{factor}**{power}"));
        }
        factors.join("*")
    }

    fn rational(&mut self) -> String {
        let degree = (self.next() % 4) as usize;
        format!("({})/({})", self.polynomial(degree), self.denominator())
    }
}

fn check(seed: u64, count: usize, real: bool) {
    let mut generator = Generator(seed);
    let symbols: &[(&str, &str)] = if real { &[("x", "Reals")] } else { &[] };
    for _ in 0..count {
        let input = generator.rational();
        let level = evidence(symbols, &input);
        assert!(
            matches!(
                level,
                EvidenceLevel::NumericallyChecked | EvidenceLevel::CedarProved
            ),
            "{input}: {level:?}"
        );
    }
}

#[test]
#[ignore = "slow: seeded property sweep"]
fn random_rational_functions_differentiate_back() {
    check(0x5eed, 30, false);
    check(0xbeef, 30, true);
}

/// Known elementary by construction, with moving repeated poles, the
/// special exponential prime, and a logarithmic derivative. A held
/// integral would differentiate back too, so require completeness.
#[test]
#[ignore = "slow: generated differential tower reductions"]
fn elementary_tower_derivatives_are_recovered() {
    use crate::engine::*;
    let mut g = Generator(8127);
    for t in ["exp(x^2+x)", "log(x^2+1)"] {
        for _ in 0..5 {
            let q = format!("({t}+x+({}))", g.small());
            let p = g.polynomial(2);
            let input = format!("({p})/{q}^2+({})*log({q})+({p})*{t}^2", g.small());
            with_plain_ctx(|ctx| {
                let x = parse(ctx, "x");
                let primitive = parse(ctx, &input);
                let derivative =
                    ctx.force(ctx.derivative(primitive, x, DerivativeOptions::default())?)?;
                let v = integrate_with(ctx, derivative, "x", "risch")?;
                assert!(
                    ctx.is_complete(v, IsCompleteOptions::default())?,
                    "{input}: {}",
                    text(ctx, v)
                );
                let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
                let level = check(
                    ctx,
                    &[Value::Expr(derivative), Value::Expr(x)],
                    &Value::Expr(v),
                )?;
                assert!(
                    matches!(
                        level,
                        EvidenceLevel::NumericallyChecked | EvidenceLevel::CedarProved
                    ),
                    "{input}: {}",
                    text(ctx, v)
                );
                Ok(())
            });
        }
    }
}

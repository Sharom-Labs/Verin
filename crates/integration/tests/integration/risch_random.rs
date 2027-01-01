//! Attacks on the tower algorithm with random towers. The derivative of an
//! elementary function must never be called not elementary, an answer must
//! differentiate back to it, and a proof with a letter must name every value
//! where it fails.
use crate::engine::*;
use crate::support::*;
use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};
use verin_integration::{TowerIntegral, integrate_over_tower};

struct Random(u64);

impl Random {
    fn below(&mut self, count: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (self.0 >> 33) as usize % count
    }

    fn choose(&mut self, from: &[&str]) -> String {
        from[self.below(from.len())].to_string()
    }

    fn number(&mut self) -> String {
        self.choose(&["(-3)", "(-2)", "(-1)", "1", "2", "3", "(1/2)", "(-2/3)"])
    }

    fn part(&mut self, of: &[String]) -> String {
        of[self.below(of.len())].clone()
    }

    fn argument(&mut self, generators: &[String]) -> String {
        let (v, w) = (self.part(generators), self.part(generators));
        let number = self.number();
        match self.below(6) {
            0 | 1 => v,
            2 => format!("{number}*{v}"),
            3 => format!("({v})^2"),
            4 => format!("1/{v}"),
            _ => format!("({v}+{number}*{w})"),
        }
    }

    /// An exponent with logarithms, where the differential equations have
    /// homogeneous solutions.
    fn resonance(&mut self, generators: &[String]) -> String {
        let (v, w) = (self.part(generators), self.part(generators));
        let (m, n) = (self.number(), self.number());
        match self.below(3) {
            0 => format!("{m}*log({v}+1)+{n}*{w}"),
            1 => format!("{m}*log({v})+1/{w}"),
            _ => format!("{m}*arctan({v})+{n}*x"),
        }
    }

    /// `x`, the given letters, and one to three nested functions.
    fn tower(&mut self, letters: &[&str]) -> Vec<String> {
        const FUNCTIONS: &[&str] = &[
            "exp", "exp", "exp", "log", "log", "log", "tan", "arctan", "sin", "cos", "tanh",
        ];
        let mut all: Vec<String> = ["x"].iter().chain(letters).map(|s| s.to_string()).collect();
        for _ in 0..1 + self.below(3) {
            let argument = if self.below(4) == 0 {
                let argument = self.resonance(&all);
                all.push(format!("exp({argument})"));
                continue;
            } else {
                self.argument(&all)
            };
            let function = self.choose(FUNCTIONS);
            all.push(format!("{function}({argument})"));
        }
        all
    }

    /// Two or three parts that can depend on each other.
    fn dependent(&mut self) -> Vec<String> {
        const PARTS: &[&str] = &[
            "exp(x)",
            "exp(2*x)",
            "exp(x+1)",
            "exp(x+log(x))",
            "exp(-x)",
            "exp(x/2)",
            "exp(1)",
            "exp(-1)",
            "exp(log(4)*x)",
            "exp(log(2)*x)",
            "exp(2*log(x)+x)",
            "log(x)",
            "log(2*x)",
            "log(x^2)",
            "log(x^2+x)",
            "log(x+1)",
            "log(2)",
            "log(4)",
            "log(x*exp(x))",
            "log(exp(x)+1)",
            "log(exp(2*x)+exp(x))",
            "sin(x)",
            "cos(2*x)",
            "tan(x/2)",
            "tan(x+1)",
            "tanh(x)",
            "arctan(x)",
            "arctan(1/x)",
            "2^x",
            "4^x",
            "sqrt(x)",
            "x^x",
        ];
        let mut all = vec!["x".to_string()];
        for _ in 0..2 + self.below(2) {
            all.push(self.choose(PARTS));
        }
        all
    }

    fn polynomial(&mut self, generators: &[String]) -> String {
        let terms: Vec<String> = (0..1 + self.below(2))
            .map(|_| {
                let (n, v, w) = (self.number(), self.part(generators), self.part(generators));
                match self.below(3) {
                    0 => n,
                    1 => format!("{n}*{v}"),
                    _ => format!("{n}*{v}*{w}"),
                }
            })
            .collect();
        format!("({})", terms.join("+"))
    }

    fn function(&mut self, generators: &[String]) -> String {
        let last = generators[generators.len() - 1].clone();
        let (p, q) = (self.polynomial(generators), self.polynomial(generators));
        match self.below(5) {
            0 | 1 => format!("{p}*{last}"),
            2 => format!("{p}*{last}+log({q})"),
            3 => format!("{p}/({last}+{})", self.number()),
            _ => format!("{p}+arctan({q})"),
        }
    }
}

/// Whether two expressions agree at a point, if it can be decided there.
fn agree(ctx: &Ctx<'_>, a: Expr, b: Expr, at: &[(Expr, Expr)]) -> Option<bool> {
    let value = |e| ctx.substitute(e, at, Default::default());
    let negative = ctx.multiply(parse(ctx, "-1"), value(b).ok()?).ok()?;
    let delta = ctx.add(value(a).ok()?, negative).ok()?;
    let zero = |part: &RealComponent| match part {
        RealComponent::Exact(q) => q.is_zero(),
        RealComponent::Enclosed(ball) => ball.contains_zero(),
    };
    match evaluate_closed(ctx, delta, 44).ok()? {
        ClosedEvaluation::Real(part) => Some(zero(&part)),
        _ => None,
    }
}

/// Integrates derivatives. Returns the number of answers, and of those that
/// were compared at a point.
fn attack(
    seed: u64,
    count: usize,
    letters: &[&str],
    parts: impl Fn(&mut Random) -> Vec<String>,
) -> (usize, usize) {
    let mut random = Random(seed);
    let (mut answers, mut compared) = (0, 0);
    for _ in 0..count {
        let generators = parts(&mut random);
        let input = random.function(&generators);
        with_plain_ctx(|ctx| {
            let x = parse(ctx, "x");
            // Some random inputs are nowhere defined, such as log(1 - 1).
            let Ok(f) = ctx
                .parse(&input, ParseOptions::default())
                .and_then(|f| ctx.derivative(f, x, DerivativeOptions::default()))
                .and_then(|f| ctx.force(f))
            else {
                return Ok(());
            };
            let f = match ctx.view(f)? {
                NodeView::Guarded { value, .. } => value,
                _ => f,
            };
            match integrate_over_tower(ctx, f, x)? {
                TowerIntegral::NotElementary { reason, .. } => panic!("D({input}): {reason}"),
                TowerIntegral::Undecided => {}
                TowerIntegral::Elementary { value, .. } => {
                    answers += 1;
                    let back = ctx.derivative(value, x, DerivativeOptions::default())?;
                    let back = ctx.force(back)?;
                    let mut decided = false;
                    for point in ["5/4", "1/3", "27/10"] {
                        let mut at = vec![(x, parse(ctx, point))];
                        at.extend(letters.iter().map(|a| (parse(ctx, a), parse(ctx, "7/5"))));
                        if let Some(equal) = agree(ctx, f, back, &at) {
                            assert!(equal, "D({input}) at {point}: {}", text(ctx, value));
                            decided = true;
                        }
                    }
                    compared += usize::from(decided);
                }
            }
            Ok(())
        });
    }
    (answers, compared)
}

#[test]
#[ignore = "slow: thousands of integrals"]
fn many_derivatives_are_integrated() {
    let (answers, compared) = attack(2, 1500, &[], |r| r.tower(&[]));
    assert!(answers >= 900 && compared >= 500, "{answers} {compared}");
}

#[test]
#[ignore = "slow: thousands of integrals"]
fn many_derivatives_with_letters_are_integrated() {
    let (answers, compared) = attack(3, 1000, &["a"], |r| r.tower(&["a"]));
    assert!(answers >= 400 && compared >= 200, "{answers} {compared}");
}

/// Dependent generators and constants give no claim, or an answer.
#[test]
#[ignore = "slow: thousands of integrals"]
fn derivatives_with_dependent_parts_are_never_refused() {
    let (answers, compared) = attack(4, 2000, &[], Random::dependent);
    assert!(answers >= 400 && compared >= 200, "{answers} {compared}");
}

#[test]
fn a_hidden_relation_gets_no_claim() {
    no_claim("exp(x)*(exp(1)*exp(-1)-1)/x");
}

fn no_claim(input: &str) {
    with_plain_ctx(|ctx| {
        let answer = integrate_over_tower(ctx, parse(ctx, input), parse(ctx, "x"))?;
        let refused = matches!(answer, TowerIntegral::NotElementary { .. });
        assert!(!refused, "{input}: {answer:?}");
        Ok(())
    });
}

/// Integrands that look like proofs of nothing elementary, because a part
/// with a hidden relation is not zero in writing.
#[test]
#[ignore = "slow: many integrands"]
fn hidden_relations_get_no_claim() {
    for input in [
        "exp(x)*(exp(1)*exp(-1)-1)/x",
        "exp(x)*(log(4)-2*log(2))/x",
        "exp(x)*(log(6)-log(2)-log(3))/x",
        "exp(log(4)*x-2*log(2)*x)/x",
        "exp(x^2)*(sin(1)^2+cos(1)^2-1)",
        "(exp(x+log(x))-x*exp(x))/x^3",
        "(log(x^2+x)-log(x)-log(x+1))*exp(x)/x",
        "(log(2*x)-log(x)-log(2))*exp(x)/x",
        "(exp(x+1)-exp(1)*exp(x))/x",
        "(tan(x)^2+1-1/cos(x)^2)*exp(x)/x",
        "(sin(2*x)-2*sin(x)*cos(x))*exp(x)/x",
        "(tanh(x)-(exp(2*x)-1)/(exp(2*x)+1))*exp(x^2)",
        "(arctan(x)+arctan(1/x))*exp(x^2)",
        "(exp(a*x+x)-exp(a*x)*exp(x))*exp(x^2)",
        "(log(a*x)-log(x)-log(a))*exp(x)/x",
        "(sqrt(a^2)-a)*exp(x^2)",
    ] {
        no_claim(input);
    }
}

/// A proof with a letter names each number in its place where the integral is
/// elementary after all.
#[test]
#[ignore = "slow: integrates at many values of a letter"]
fn proofs_with_a_letter_name_their_exceptions() {
    let mut random = Random(5);
    let (mut claims, mut exceptions_met) = (0, 0);
    for _ in 0..400 {
        let mut generators = random.tower(&[]);
        generators.truncate(3);
        let (v, w) = (random.part(&generators), random.part(&generators));
        let n = random.number();
        let exponent = match random.below(4) {
            0 => format!("a*{v}+{n}*x"),
            1 => format!("a*log({v})+{n}*x"),
            2 => format!("a*log(x)+{n}*{w}"),
            _ => format!("a*x^2+{n}*{v}"),
        };
        let factor = random.polynomial(&generators);
        let input = format!("{factor}*exp({exponent})/x");
        with_plain_ctx(|ctx| {
            let (x, a) = (parse(ctx, "x"), parse(ctx, "a"));
            let f = parse(ctx, &input);
            let answer = match integrate_over_tower(ctx, f, x) {
                Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => return Ok(()),
                answer => answer?,
            };
            let TowerIntegral::NotElementary { exceptions, .. } = answer else {
                return Ok(());
            };
            claims += 1;
            for number in ["0", "1", "2", "-1", "3", "1/2", "-2"] {
                let number = parse(ctx, number);
                let at = |e| ctx.substitute(e, &[(a, number)], Default::default());
                let Ok(special) = at(f) else { continue };
                if !matches!(
                    integrate_over_tower(ctx, special, x)?,
                    TowerIntegral::Elementary { .. }
                ) {
                    continue;
                }
                exceptions_met += 1;
                let zero = parse(ctx, "0");
                let named = exceptions
                    .zeros
                    .iter()
                    .any(|set| set.iter().all(|&e| at(e).is_ok_and(|e| e == zero)));
                assert!(
                    named || exceptions.arithmetic,
                    "{input} at a = {}",
                    text(ctx, number)
                );
            }
            Ok(())
        });
    }
    assert!(
        claims >= 100 && exceptions_met >= 30,
        "{claims} {exceptions_met}"
    );
}

/// A hard integrand ends without an answer after a bounded amount of work.
/// Unbounded, this one took more than 20 s.
#[test]
#[ignore = "slow: uses up the allowance"]
fn hard_integrands_are_given_up() {
    with_plain_ctx(|ctx| {
        let x = parse(ctx, "x");
        let f = parse(
            ctx,
            "(-1)+log((-1)*a*cot(x)+2/3*x^2)-1/3*arctan((-1)*cot(x)^2)",
        );
        let f = ctx.force(ctx.derivative(f, x, DerivativeOptions::default())?)?;
        let answer = integrate_over_tower(ctx, f, x)?;
        assert!(matches!(answer, TowerIntegral::Undecided), "{answer:?}");
        Ok(())
    });
}

/// The derivative of each of these answers is compared with the integrand at
/// points where a part is as large as `exp(2^60)`. Exact sums of such numbers
/// once filled the memory.
#[test]
#[ignore = "slow: large integrands"]
fn checks_of_large_values_end() {
    for input in [
        "1/2*tan(2*log(exp(tan(x^2))^2-2)-3*log(tan(x^2)^2-2)+1/tan(x^2))*exp(tan(x^2))\
         +2*log(2*tan(x^2)^2+2/3)",
        "tanh(a*x)^2*x/(x+log(tanh(a*x)^2))*sinh(1/log(tanh(a*x)^2))+2*log(2-x)-2*arctan(x)",
    ] {
        with_plain_ctx(|ctx| {
            let x = parse(ctx, "x");
            let f = ctx.derivative(parse(ctx, input), x, DerivativeOptions::default())?;
            let f = ctx.force(ctx.together(f, Default::default())?)?;
            let f = match ctx.view(f)? {
                NodeView::Guarded { value, .. } => value,
                _ => f,
            };
            ctx.force(ctx.integrate(f, x, IntegrateOptions::default())?)?;
            Ok(())
        });
    }
}

/// The answer is found at once, but the exact comparison of its derivative
/// with the expanded integrand would take minutes.
#[test]
#[ignore = "slow: a large integrand"]
fn a_large_answer_is_checked_in_bounded_time() {
    with_plain_ctx(|ctx| {
        let x = parse(ctx, "x");
        let f = parse(ctx, "(-3)*cot(cot(x))^2/(cot(cot(x))-3*cot(cot(x))^2)");
        let f = ctx.force(ctx.derivative(f, x, DerivativeOptions::default())?)?;
        let f = ctx.force(ctx.expand(f, Default::default())?)?;
        let f = match ctx.view(f)? {
            NodeView::Guarded { value, .. } => value,
            _ => f,
        };
        ctx.force(ctx.integrate(f, x, IntegrateOptions::default())?)?;
        Ok(())
    });
}

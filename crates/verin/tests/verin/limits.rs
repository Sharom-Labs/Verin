//! Property: the limit at `∞` of random products, quotients, and sums of
//! functions of different growth agrees with guaranteed enclosures of the
//! expression far out. An undecided limit makes no claim, but most of these
//! are decided.

use std::sync::Arc;

use verin::*;

fn parse(ctx: &Ctx<'_>, text: &str) -> Expr {
    ctx.parse(text, ParseOptions::default()).unwrap()
}

fn text(ctx: &Ctx<'_>, e: Expr) -> String {
    ctx.to_text(e, ToTextOptions::default()).unwrap()
}

/// Runs `body` in a fresh workspace, not measured.
fn with_plain_ctx(body: impl FnOnce(&Ctx<'_>) -> Result<(), Error>) {
    Workspace::new(verin::registry())
        .run(Arc::new(Settings::default()), &Run::unlimited(), body)
        .unwrap()
}

const GROWTH: [&str; 22] = [
    "x",
    "x^2",
    "sqrt(x)",
    "log(x)",
    "exp(x)",
    "exp(-x)",
    "exp(-2*x)",
    "exp(sqrt(x))",
    "sinh(x)",
    "cosh(x)",
    "sinh(2*x)",
    "tanh(x)",
    "cosh(x/2)",
    "arctan(x)",
    "sin(x)",
    "gamma_function(x)",
    "log_gamma(x)",
    "airy_ai(x)",
    "airy_bi(x)",
    "modified_bessel_first_kind(x, 0)",
    "modified_bessel_second_kind(x, 1)",
    "imaginary_error_function(x)",
];
/// Where the values are taken, the second well past the first.
const FAR: [&str; 2] = ["900", "3600"];

/// How many of [`GROWTH`] have cheap enclosures.
const ELEMENTARY: usize = 13;

struct Numbers {
    state: u64,
    /// Only the first so many of [`GROWTH`] are used.
    pool: usize,
}

impl Numbers {
    fn next(&mut self, below: usize) -> usize {
        self.state = self
            .state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((self.state >> 33) % below as u64) as usize
    }

    fn piece(&mut self) -> &'static str {
        GROWTH[self.next(self.pool)]
    }

    fn expression(&mut self) -> String {
        let (f, g, h) = (self.piece(), self.piece(), self.piece());
        let c = self.next(3) + 1;
        match self.next(6) {
            0 => format!("({f})*({g})"),
            1 => format!("({f})/({g})"),
            2 => format!("({f})*({g})/({h})"),
            3 => format!("({f}) - {c}*({g})"),
            4 => format!("(({f}) + {c}*({g}))/({h})"),
            _ => format!("({f})*(({g}) - {c}*({h}))"),
        }
    }
}

/// Bounds of the closed real `e`, or `None` where the precision is not
/// reached (a value too close to zero).
fn bounds(ctx: &Ctx<'_>, e: Expr) -> Result<Option<(Rational, Rational)>, Error> {
    let options = NumericOptions {
        bits: Some(Integer::from_i64(80)),
        ..Default::default()
    };
    let Ok(value) = ctx.numeric(e, options) else {
        return Ok(None);
    };
    let interval = ctx.enclosure(value, EnclosureOptions::default())?;
    let exact = |e: Expr| {
        Ok::<_, Error>(match ctx.view(e)? {
            NodeView::Rational(q) => Some(q.clone()),
            NodeView::Integer(n) => Some(Rational::from_integer(n.clone())),
            _ => None,
        })
    };
    let NodeView::Call { arguments, .. } = ctx.view(interval)? else {
        return Ok(None);
    };
    let (Some(low), Some(high)) = (exact(arguments[0])?, exact(arguments[1])?) else {
        return Ok(None);
    };
    Ok(Some((low, high)))
}

/// Whether the values agree with the limit `claim` (`None`: no claim, or no
/// value to compare with).
fn agrees(ctx: &Ctx<'_>, input: &str, claim: Expr) -> Result<Option<bool>, Error> {
    let shown = text(ctx, claim);
    if shown.starts_with("limit(") || shown.starts_with("no_limit(") {
        return Ok(None);
    }
    let infinite = shown == "∞" || shown == "-∞";
    let mut values = Vec::new();
    for at in FAR {
        let (e, x) = (parse(ctx, input), parse(ctx, "x"));
        let e = ctx.substitute(e, &[(x, parse(ctx, at))], SubstituteOptions::default())?;
        let e = ctx.force(e)?;
        let e = if infinite {
            e
        } else {
            ctx.add(e, ctx.multiply(ctx.integer(Integer::from_i64(-1))?, claim)?)?
        };
        match ctx.view(e)? {
            NodeView::Integer(n) if n.is_zero() => return Ok(Some(true)),
            _ => {}
        }
        match bounds(ctx, e)? {
            Some(bounds) => values.push(bounds),
            None => return Ok(None),
        }
    }
    let (near, far) = (&values[0], &values[1]);
    let size = |(low, high): &(Rational, Rational)| {
        let (low, high) = (low.abs(), high.abs());
        if low < high { high } else { low }
    };
    // At least a tenth of change: a value on its way to another finite limit
    // hardly moves, and the slowest terms here, `log(x)` and `1/log(x)`,
    // change by a sixth.
    let less_by_a_tenth = |a: &Rational, b: &Rational| {
        let times = |q: &Rational, n: i64| {
            let n = Rational::from_integer(Integer::from_i64(n));
            q.multiply(&n, &Run::unlimited()).unwrap()
        };
        times(a, 10) < times(b, 9)
    };
    Ok(Some(match shown.as_str() {
        "∞" => far.0.signum() > 0 && less_by_a_tenth(&near.1, &far.0),
        "-∞" => far.1.signum() < 0 && less_by_a_tenth(&near.0.negate(), &far.1.negate()),
        // The distance from the claimed value shrinks.
        _ => size(far).is_zero() || less_by_a_tenth(&size(far), &size(near)),
    }))
}

/// The comparison itself: it accepts the right limit and no other.
#[test]
#[ignore = "slow: enclosures of large values"]
fn false_limits_disagree_with_values_far_out() {
    with_plain_ctx(|ctx| {
        for (input, right, wrong) in [
            ("cosh(x)*exp(-x)", "1/2", ["0", "1", "∞", "-∞"]),
            ("sinh(x)*exp(-x)", "1/2", ["0", "1", "∞", "-∞"]),
            ("arctan(x)", "π/2", ["0", "2", "∞", "-∞"]),
            ("exp(x)/cosh(x)", "2", ["0", "1", "∞", "-∞"]),
            ("log(x)", "∞", ["0", "1", "100", "-∞"]),
            ("-log(x)", "-∞", ["0", "1", "-100", "∞"]),
            (
                "(x + log_gamma(x))/log_gamma(x)",
                "1",
                ["0", "2", "∞", "-∞"],
            ),
        ] {
            let claim = |text| agrees(ctx, input, parse(ctx, text));
            assert_eq!(claim(right)?, Some(true), "{input} → {right}");
            for value in wrong {
                assert_eq!(claim(value)?, Some(false), "{input} → {value}");
            }
        }
        Ok(())
    });
}

fn growth_agrees_with_values(pool: usize, seed: u64, count: usize) {
    let mut numbers = Numbers { state: seed, pool };
    let mut wrong = String::new();
    let mut compared = 0;
    for _ in 0..count {
        let input = numbers.expression();
        with_plain_ctx(|ctx| {
            let domain = Some(parse(ctx, "PositiveReals"));
            let x = ctx.symbol(
                "x",
                SymbolOptions {
                    domain,
                    ..Default::default()
                },
            )?;
            let to = Some(parse(ctx, "infinity"));
            let options = LimitOptions {
                to,
                ..Default::default()
            };
            let claim = ctx.force(ctx.limit(parse(ctx, &input), x, options)?)?;
            match agrees(ctx, &input, claim)? {
                Some(true) => compared += 1,
                Some(false) => wrong.push_str(&format!("{input}: {}\n", text(ctx, claim))),
                None => {}
            }
            Ok(())
        });
    }
    assert!(wrong.is_empty(), "{wrong}");
    assert!(2 * compared > count, "{compared} of {count} compared");
}

/// Regular tier: one expression of elementary functions.
#[test]
fn a_limit_of_elementary_functions_agrees_with_values_far_out() {
    growth_agrees_with_values(ELEMENTARY, 7, 1);
}

#[test]
#[ignore = "slow: enclosures of large values"]
fn limits_of_elementary_functions_agree_with_values_far_out() {
    growth_agrees_with_values(ELEMENTARY, 7, 3);
}

#[test]
#[ignore = "slow: enclosures of large values"]
fn limits_of_growth_functions_agree_with_values_far_out() {
    growth_agrees_with_values(GROWTH.len(), 5, 40);
}

#[test]
#[ignore = "slow: enclosures of large values"]
fn limits_of_growth_functions_agree_with_values_far_out_more_often() {
    growth_agrees_with_values(GROWTH.len(), 1224, 600);
}

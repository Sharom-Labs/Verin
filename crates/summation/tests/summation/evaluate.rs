//! Values of expressions, by a reading of them that shares nothing with the
//! crate: exact where everything is rational, and in floating point else.

use crate::engine::*;

#[derive(Clone, Debug)]
pub enum Number {
    Exact(Rational),
    Real(f64),
}

use Number::{Exact, Real};

pub fn exact(value: i64) -> Number {
    Exact(Rational::from_integer(Integer::from_i64(value)))
}

pub fn ratio(numerator: i64, denominator: i64) -> Rational {
    let run = Run::unlimited();
    Rational::new(
        Integer::from_i64(numerator),
        Integer::from_i64(denominator),
        &run,
    )
    .unwrap()
}

impl Number {
    pub fn real(&self) -> f64 {
        match self {
            Exact(value) => {
                // Both parts can be too large for a float.
                let (above, below) = (value.numerator(), value.denominator());
                let shift = above
                    .bit_length()
                    .max(below.bit_length())
                    .saturating_sub(900);
                let part = |value: &Integer| {
                    let mut total = 0.0;
                    for digit in value.to_string().trim_start_matches('-').bytes() {
                        total = total * 10.0 + f64::from(digit - b'0');
                    }
                    if value.is_negative() { -total } else { total }
                };
                if shift == 0 {
                    return part(above) / part(below);
                }
                let (above, below) = (above.to_string(), below.to_string());
                let lead = |text: &str| -> (f64, i32) {
                    let digits = text.trim_start_matches('-');
                    let kept = &digits[..digits.len().min(18)];
                    let sign = if text.starts_with('-') { -1.0 } else { 1.0 };
                    (
                        sign * kept.parse::<f64>().unwrap(),
                        (digits.len() - kept.len()) as i32,
                    )
                };
                let ((a, i), (b, j)) = (lead(&above), lead(&below));
                a / b * 10f64.powi(i - j)
            }
            Real(value) => *value,
        }
    }

    pub fn is_zero(&self) -> bool {
        matches!(self, Exact(value) if value.is_zero())
    }

    pub fn add(&self, other: &Number) -> Number {
        match (self, other) {
            (Exact(a), Exact(b)) => Exact(a.add(b, &Run::unlimited()).unwrap()),
            _ => Real(self.real() + other.real()),
        }
    }

    pub fn multiply(&self, other: &Number) -> Number {
        match (self, other) {
            (Exact(a), Exact(b)) => Exact(a.multiply(b, &Run::unlimited()).unwrap()),
            _ => Real(self.real() * other.real()),
        }
    }

    fn integer(&self) -> Option<i64> {
        match self {
            Exact(value) if value.is_integer() => value.numerator().to_i64(),
            _ => None,
        }
    }

    /// The same number, or nearly the same when one is a float, compared with
    /// both and with `size`.
    pub fn agrees(&self, other: &Number, size: f64) -> bool {
        match (self, other) {
            (Exact(a), Exact(b)) => a == b,
            _ => {
                let (a, b) = (self.real(), other.real());
                (a - b).abs() <= 1e-7 * a.abs().max(b.abs()).max(size)
            }
        }
    }

    fn power(&self, exponent: &Number) -> Option<Number> {
        let Some(steps) = exponent.integer() else {
            let base = self.real();
            return (base > 0.0).then(|| Real(base.powf(exponent.real())));
        };
        if self.is_zero() && steps < 0 {
            return None;
        }
        match self {
            Exact(value) => {
                let run = Run::unlimited();
                let mut total = Rational::ONE;
                for _ in 0..steps.abs() {
                    total = total.multiply(value, &run).unwrap();
                }
                Some(Exact(if steps < 0 {
                    Rational::ONE.divide(&total, &run).unwrap()
                } else {
                    total
                }))
            }
            Real(value) => Some(Real(value.powi(steps as i32))),
        }
    }

    fn gamma(&self) -> Option<Number> {
        match self.integer() {
            Some(at) if at <= 0 => None,
            Some(at) if at < 300 => {
                let mut total = exact(1);
                for factor in 2..at {
                    total = total.multiply(&exact(factor));
                }
                Some(total)
            }
            _ => Some(Real(gamma(self.real()))),
        }
    }
}

/// `Γ(x)` by Stirling's series after steps to the right.
fn gamma(mut x: f64) -> f64 {
    let mut scale = 1.0;
    while x < 20.0 {
        scale /= x;
        x += 1.0;
    }
    let y = 1.0 / (x * x);
    let series = (1.0 / 12.0 - y * (1.0 / 360.0 - y / 1260.0)) / x;
    scale * ((x - 0.5) * x.ln() - x + series).exp() * std::f64::consts::TAU.sqrt()
}

/// `ψ(x)`.
fn digamma(mut x: f64) -> f64 {
    let mut total = 0.0;
    while x < 20.0 {
        total -= 1.0 / x;
        x += 1.0;
    }
    let y = 1.0 / (x * x);
    total + x.ln() - 0.5 / x - y * (1.0 / 12.0 - y * (1.0 / 120.0 - y / 252.0))
}

/// `Σ_{n≥0} (n+x)^(-s)`.
fn zeta(s: i32, mut x: f64) -> f64 {
    let mut total = 0.0;
    while x < 20.0 {
        total += x.powi(-s);
        x += 1.0;
    }
    let order = f64::from(s);
    total + x.powi(1 - s) / (order - 1.0) + x.powi(-s) / 2.0 + order * x.powi(-s - 1) / 12.0
        - order * (order + 1.0) * (order + 2.0) * x.powi(-s - 3) / 720.0
}

/// The value where the symbols have these values; `None` where it is not
/// defined.
pub fn evaluate(ctx: &Ctx<'_>, e: Expr, values: &[(Expr, Number)]) -> Option<Number> {
    if let Some((_, value)) = values.iter().find(|(symbol, _)| *symbol == e) {
        return Some(value.clone());
    }
    let (function, arguments) = match ctx.view(e).unwrap() {
        NodeView::Integer(value) => return Some(Exact(Rational::from_integer(value.clone()))),
        NodeView::Rational(value) => return Some(Exact(value.clone())),
        NodeView::Call {
            function,
            arguments,
        } => (function, arguments),
        NodeView::Guarded { value, conditions } => {
            for condition in conditions {
                let NodeView::Call { arguments, .. } = ctx.view(*condition).unwrap() else {
                    panic!("a condition without arguments");
                };
                let [left, right] = arguments else {
                    panic!("a condition of another form");
                };
                let left = evaluate(ctx, *left, values)?;
                if left.agrees(&evaluate(ctx, *right, values)?, 1.0) {
                    return None;
                }
            }
            return evaluate(ctx, value, values);
        }
        other => panic!("no value for {other:?}"),
    };
    let named = |name: &str| ctx.registry().function(name) == Some(function);
    if named("sum") {
        return nested(ctx, arguments, values);
    }
    let parts: Vec<Number> = arguments
        .iter()
        .map(|part| evaluate(ctx, *part, values))
        .collect::<Option<_>>()?;
    if function == BuiltinFunction::Add.id() {
        return Some(parts.iter().fold(exact(0), |sum, part| sum.add(part)));
    }
    if function == BuiltinFunction::Multiply.id() {
        return Some(
            parts
                .iter()
                .fold(exact(1), |product, part| product.multiply(part)),
        );
    }
    match &parts[..] {
        [] if named("pi") => Some(Real(std::f64::consts::PI)),
        [base, exponent] if function == BuiltinFunction::Power.id() => base.power(exponent),
        [x] if function == BuiltinFunction::Exp.id() => Some(Real(x.real().exp())),
        [x] if function == BuiltinFunction::Log.id() => Some(Real(x.real().ln())),
        [x] if function == BuiltinFunction::Cos.id() => Some(Real(x.real().cos())),
        [x] if function == BuiltinFunction::Sin.id() => Some(Real(x.real().sin())),
        [x] if named("factorial") => x.add(&exact(1)).gamma(),
        [x] if named("gamma_function") => x.gamma(),
        [x, order] if named("polygamma") => {
            x.gamma()?;
            let order = order.integer()? as i32;
            Some(Real(if order == 0 {
                digamma(x.real())
            } else {
                let sign = if order % 2 == 0 { -1.0 } else { 1.0 };
                let factorial: f64 = (1..=order).map(f64::from).product();
                sign * factorial * zeta(order + 1, x.real())
            }))
        }
        [s] if named("zeta_function") => Some(Real(zeta(s.integer()? as i32, 1.0))),
        [s, x] if named("zeta_function") => Some(Real(zeta(s.integer()? as i32, x.real()))),
        _ => panic!("no value for {:?}", ctx.view(e)),
    }
}

/// `sum(lambda, (low, high))`.
fn nested(ctx: &Ctx<'_>, arguments: &[Expr], values: &[(Expr, Number)]) -> Option<Number> {
    let NodeView::Call {
        arguments: &[low, high],
        ..
    } = ctx.view(arguments[1]).unwrap()
    else {
        panic!("a sum without a range");
    };
    let low = evaluate(ctx, low, values)?.integer()?;
    let high = evaluate(ctx, high, values)?.integer()?;
    let mut total = exact(0);
    for index in low..=high {
        let at = ctx.integer(Integer::from_i64(index)).unwrap();
        let term = verin_rewriting::binder::instantiate(ctx, arguments[0], &[at]).ok()?;
        total = total.add(&evaluate(ctx, term, values)?);
    }
    Some(total)
}

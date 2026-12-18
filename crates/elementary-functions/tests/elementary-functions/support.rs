use std::cmp::Ordering;
use std::collections::HashMap;
use std::sync::{Arc, OnceLock};

use verin_arithmetic::{Ball, Dyadic, Integer, Rational};
use verin_execution::Run;
use verin_kernel::*;

/// Kernel, core functions, sets, printing, parsing, and elementary functions.
pub fn registry() -> Arc<Registry> {
    static REGISTRY: OnceLock<Arc<Registry>> = OnceLock::new();
    REGISTRY
        .get_or_init(|| {
            let mut builder = RegistryBuilder::new();
            verin_core_functions::register(&mut builder).unwrap();
            verin_sets::register(&mut builder).unwrap();
            verin_elementary_functions::register(&mut builder).unwrap();
            verin_printing::register(&mut builder).unwrap();
            verin_parsing::register(&mut builder).unwrap();
            Arc::new(
                builder
                    .finish(
                        &[
                            verin_parsing::OPERATIONS,
                            verin_printing::OPERATIONS,
                            verin_elementary_functions::OPERATIONS,
                        ]
                        .concat(),
                    )
                    .unwrap(),
            )
        })
        .clone()
}

/// Runs `body` in a fresh, measured workspace.
pub fn with_ctx<R>(body: impl FnOnce(&Ctx<'_>) -> Result<R, Error>) -> R {
    with_settings(Settings::default(), body)
}

pub fn with_settings<R>(settings: Settings, body: impl FnOnce(&Ctx<'_>) -> Result<R, Error>) -> R {
    let test = verin_test_support::start();
    let workspace = Workspace::new(registry());
    test.track_engine_memory(workspace.engine_memory());
    let run = Run::unlimited();
    let result = workspace.run(Arc::new(settings), &run, body).unwrap();
    drop(workspace);
    test.finish();
    result
}

pub fn int(ctx: &Ctx<'_>, value: i64) -> Expr {
    ctx.integer(Integer::from_i64(value)).unwrap()
}

pub fn rational(ctx: &Ctx<'_>, numerator: i64, denominator: i64) -> Rational {
    Rational::new(
        Integer::from_i64(numerator),
        Integer::from_i64(denominator),
        ctx.run(),
    )
    .unwrap()
}

pub fn number(ctx: &Ctx<'_>, value: &Rational) -> Expr {
    if value.is_integer() {
        ctx.integer(value.numerator().clone()).unwrap()
    } else {
        ctx.rational(value.clone()).unwrap()
    }
}

pub fn fraction(ctx: &Ctx<'_>, numerator: i64, denominator: i64) -> Expr {
    number(ctx, &rational(ctx, numerator, denominator))
}

pub fn symbol(ctx: &Ctx<'_>, name: &str) -> Expr {
    ctx.symbol(name, SymbolOptions::default()).unwrap()
}

/// A symbol declared in the standard set `domain`.
pub fn member(ctx: &Ctx<'_>, name: &str, domain: &str) -> Expr {
    let set = constant(ctx, domain);
    let options = SymbolOptions {
        domain: Some(set),
        ..SymbolOptions::default()
    };
    ctx.symbol(name, options).unwrap()
}

/// A registered nullary function: `pi`, `E`, `I`, `Reals`, ...
pub fn constant(ctx: &Ctx<'_>, name: &str) -> Expr {
    ctx.construct(ctx.registry().function(name).unwrap(), &[])
        .unwrap()
}

pub fn call(ctx: &Ctx<'_>, function: BuiltinFunction, argument: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(function, &[argument])
}

pub fn pi(ctx: &Ctx<'_>) -> Expr {
    constant(ctx, "pi")
}

pub fn i(ctx: &Ctx<'_>) -> Expr {
    constant(ctx, "I")
}

/// `q·π`.
pub fn pi_times(ctx: &Ctx<'_>, numerator: i64, denominator: i64) -> Expr {
    ctx.multiply(fraction(ctx, numerator, denominator), pi(ctx))
        .unwrap()
}

pub fn negate(ctx: &Ctx<'_>, e: Expr) -> Expr {
    ctx.multiply(int(ctx, -1), e).unwrap()
}

pub fn sqrt(ctx: &Ctx<'_>, e: Expr) -> Expr {
    call(ctx, BuiltinFunction::Sqrt, e).unwrap()
}

pub fn not_equal_zero(ctx: &Ctx<'_>, e: Expr) -> Expr {
    ctx.construct_builtin(BuiltinFunction::NotEqual, &[e, int(ctx, 0)])
        .unwrap()
}

pub fn guarded(ctx: &Ctx<'_>, value: Expr, conditions: &[Expr]) -> Expr {
    ctx.guarded(value, conditions).unwrap()
}

pub fn is_undefined(result: Result<Expr, Error>) -> bool {
    matches!(
        result,
        Err(Error {
            kind: ErrorKind::Undefined { .. },
            ..
        })
    )
}

pub fn line(ctx: &Ctx<'_>, e: Expr) -> String {
    let mut out = String::new();
    verin_printing::write_text(ctx, e, verin_printing::Form::OneLine, &mut out).unwrap();
    out
}

pub fn parse(ctx: &Ctx<'_>, text: &str) -> Expr {
    verin_parsing::parse(ctx, text, false).unwrap()
}

/// A complex box: every `a + b i` with `a` in `real`, `b` in `imaginary`.
#[derive(Clone, Debug)]
pub struct Region {
    pub real: Ball,
    pub imaginary: Ball,
}

fn zero_ball() -> Ball {
    Ball::from_dyadic(Dyadic::ZERO)
}

impl Region {
    pub fn real(real: Ball) -> Region {
        Region {
            real,
            imaginary: zero_ball(),
        }
    }

    pub fn exact(ctx: &Ctx<'_>, real: &Rational, imaginary: &Rational) -> Region {
        Region {
            real: Ball::from_rational(real, PRECISION + 32, ctx.run()).unwrap(),
            imaginary: Ball::from_rational(imaginary, PRECISION + 32, ctx.run()).unwrap(),
        }
    }

    /// Whether the two boxes share a point (necessary for equal values).
    pub fn overlaps(&self, other: &Region) -> bool {
        overlap(&self.real, &other.real) && overlap(&self.imaginary, &other.imaginary)
    }

    /// Whether both parts are narrower than `2^-bits`: the width is twice
    /// the radius.
    pub fn narrower_than(&self, bits: i64) -> bool {
        let limit = Dyadic::power_of_two(-bits - 1);
        *self.real.radius() < limit && *self.imaginary.radius() < limit
    }
}

/// Whether two balls share a point: they do unless one lies wholly above
/// the other.
fn overlap(a: &Ball, b: &Ball) -> bool {
    !matches!(a.compare(b), Some(Ordering::Less | Ordering::Greater))
}

/// The working precision the tests ask for.
pub const PRECISION: u64 = 128;

fn encode_ball(ball: &Ball, out: &mut Vec<Value>) {
    for dyadic in [ball.midpoint(), ball.radius()] {
        out.push(Value::Integer(dyadic.mantissa().clone()));
        out.push(Value::Integer(Integer::from_i64(dyadic.exponent())));
    }
}

fn decode_ball(parts: &[Value]) -> Ball {
    let [
        Value::Integer(mantissa),
        Value::Integer(exponent),
        Value::Integer(radius_mantissa),
        Value::Integer(radius_exponent),
    ] = parts
    else {
        panic!("a ball is four integers: {parts:?}")
    };
    let midpoint = Dyadic::from_parts(mantissa.clone(), exponent.to_i64().unwrap()).unwrap();
    let radius =
        Dyadic::from_parts(radius_mantissa.clone(), radius_exponent.to_i64().unwrap()).unwrap();
    Ball::new(midpoint, &radius).unwrap()
}

pub fn encode(region: &Region) -> Value {
    let mut parts = Vec::new();
    encode_ball(&region.real, &mut parts);
    encode_ball(&region.imaginary, &mut parts);
    Value::List(parts)
}

/// Calls the enclosure property of `function` (looked up through the
/// registry, as the checker does).
pub fn enclose(
    ctx: &Ctx<'_>,
    function: FunctionId,
    arguments: &[Region],
    precision: u64,
) -> Result<Region, Error> {
    let key = ctx.registry().property_key("enclosure").unwrap();
    let Some(PropertyValue::Native(hook)) = ctx.property(function, key) else {
        panic!("no enclosure for {function:?}")
    };
    let mut values = vec![Value::Integer(Integer::from_i64(precision as i64))];
    values.extend(arguments.iter().map(encode));
    let Value::List(parts) = hook(ctx, &values)? else {
        panic!("an enclosure is a list")
    };
    Ok(Region {
        real: decode_ball(&parts[..4]),
        imaginary: decode_ball(&parts[4..]),
    })
}

pub fn enclose_named(ctx: &Ctx<'_>, name: &str, arguments: &[Region]) -> Result<Region, Error> {
    enclose(
        ctx,
        ctx.registry().function(name).unwrap(),
        arguments,
        PRECISION,
    )
}

/// A decimal such as `2.718281828` as an exact rational.
pub fn decimal(text: &str) -> Rational {
    let run = Run::unlimited();
    let (negative, digits) = match text.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, text),
    };
    let (whole, fraction) = digits.split_once('.').unwrap_or((digits, ""));
    let numerator = Integer::parse_decimal(&format!("{whole}{fraction}"), &run).unwrap();
    let numerator = if negative {
        numerator.negate()
    } else {
        numerator
    };
    let denominator = Integer::from_i64(10)
        .power(fraction.len() as u32, &run)
        .unwrap();
    Rational::new(numerator, denominator, &run).unwrap()
}

/// The interval `[value - 10^-digits, value + 10^-digits]` as a ball.
pub fn reference(text: &str) -> Ball {
    let run = Run::unlimited();
    let value = decimal(text);
    let digits = text.split_once('.').map_or(0, |(_, f)| f.len());
    let tolerance = Rational::new(
        Integer::ONE,
        Integer::from_i64(10).power(digits as u32, &run).unwrap(),
        &run,
    )
    .unwrap();
    let center = Ball::from_rational(&value, 400, &run).unwrap();
    let (radius, _) = Dyadic::from_rational(
        &tolerance,
        30,
        verin_arithmetic::Rounding::TowardPositiveInfinity,
        &run,
    )
    .unwrap();
    center
        .add(&Ball::new(Dyadic::ZERO, &radius).unwrap(), 400)
        .unwrap()
}

/// Evaluates an expression as a complex box at a point (symbols to exact
/// rationals), independently of construction: numbers, sums, products,
/// integer powers, square roots of nonnegative rationals and of `-1`, and
/// calls through the enclosure property. `None` where a guard fails or
/// the expression is outside this fragment.
pub fn evaluate(ctx: &Ctx<'_>, e: Expr, point: &HashMap<Expr, Rational>) -> Option<Region> {
    let run = ctx.run();
    let w = PRECISION + 32;
    Some(match ctx.view(e).unwrap() {
        NodeView::Integer(value) => Region::exact(
            ctx,
            &Rational::from_integer(value.clone()),
            &zero_rational(),
        ),
        NodeView::Rational(value) => Region::exact(ctx, value, &zero_rational()),
        NodeView::Symbol(_) => Region::exact(ctx, point.get(&e)?, &zero_rational()),
        NodeView::Guarded { value, conditions } => {
            for &condition in conditions {
                let NodeView::Call {
                    function,
                    arguments: [left, right],
                } = ctx.view(condition).unwrap()
                else {
                    return None;
                };
                if function != BuiltinFunction::NotEqual.id() {
                    return None;
                }
                let difference = ctx.add(*left, negate(ctx, *right)).unwrap();
                let value = evaluate(ctx, difference, point)?;
                let zero = zero_ball();
                if value.real.compare(&zero).is_none() && value.imaginary.compare(&zero).is_none() {
                    return None;
                }
            }
            evaluate(ctx, value, point)?
        }
        NodeView::Call {
            function,
            arguments,
        } => {
            let mut values = Vec::new();
            for &argument in arguments {
                values.push(evaluate(ctx, argument, point)?);
            }
            if function == BuiltinFunction::Add.id() {
                let mut sum = Region::real(zero_ball());
                for value in &values {
                    sum = Region {
                        real: sum.real.add(&value.real, w).unwrap(),
                        imaginary: sum.imaginary.add(&value.imaginary, w).unwrap(),
                    };
                }
                sum
            } else if function == BuiltinFunction::Multiply.id() {
                let mut product = Region::real(Ball::from_dyadic(Dyadic::ONE));
                for value in &values {
                    product = multiply(&product, value, w, run);
                }
                product
            } else if function == BuiltinFunction::Power.id() {
                power(ctx, arguments[0], arguments[1], &values[0], w, run)?
            } else {
                enclose(ctx, function, &values, PRECISION).ok()?
            }
        }
        _ => return None,
    })
}

fn zero_rational() -> Rational {
    Rational::from_integer(Integer::ZERO)
}

fn multiply(a: &Region, b: &Region, w: u64, run: &Run) -> Region {
    let real = a
        .real
        .multiply(&b.real, w, run)
        .unwrap()
        .subtract(&a.imaginary.multiply(&b.imaginary, w, run).unwrap(), w)
        .unwrap();
    let imaginary = a
        .real
        .multiply(&b.imaginary, w, run)
        .unwrap()
        .add(&a.imaginary.multiply(&b.real, w, run).unwrap(), w)
        .unwrap();
    Region { real, imaginary }
}

fn power(
    ctx: &Ctx<'_>,
    base: Expr,
    exponent: Expr,
    value: &Region,
    w: u64,
    run: &Run,
) -> Option<Region> {
    match ctx.view(exponent).unwrap() {
        NodeView::Integer(n) => {
            let n = n.to_i64()?;
            let mut result = Region::real(Ball::from_dyadic(Dyadic::ONE));
            for _ in 0..n.unsigned_abs() {
                result = multiply(&result, value, w, run);
            }
            if n < 0 {
                // 1 / (a + bi) = (a - bi) / (a² + b²).
                let norm = result
                    .real
                    .multiply(&result.real, w, run)
                    .unwrap()
                    .add(
                        &result
                            .imaginary
                            .multiply(&result.imaginary, w, run)
                            .unwrap(),
                        w,
                    )
                    .unwrap();
                result = Region {
                    real: result.real.divide(&norm, w, run).ok()?,
                    imaginary: result.imaginary.negate().divide(&norm, w, run).ok()?,
                };
            }
            Some(result)
        }
        NodeView::Rational(q)
            if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2) =>
        {
            match ctx.view(base).unwrap() {
                NodeView::Integer(n) if n.to_i64() == Some(-1) => Some(Region {
                    real: zero_ball(),
                    imaginary: Ball::from_dyadic(Dyadic::ONE),
                }),
                NodeView::Integer(n) if n.signum() >= 0 => {
                    Some(Region::real(value.real.square_root(w, run).ok()?))
                }
                NodeView::Rational(r) if r.signum() >= 0 => {
                    Some(Region::real(value.real.square_root(w, run).ok()?))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

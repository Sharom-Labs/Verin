//! Expressions as elements of a tower. Arguments with rational ratios
//! share one generator; every generator is admitted by a proof that it is
//! transcendental over the ones before it and adds no constant. Symbols
//! free of the variable are letters, the last variables of the field.
use super::letters::MOST_LETTERS;
use super::*;
use verin_kernel::{FunctionId, IdMap};

/// Multiples of one argument above this give polynomials of that degree.
const LARGEST_MULTIPLE: i64 = 64;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    Exp,
    Sinh,
    Cosh,
    Tanh,
    Coth,
    Sech,
    Csch,
    Sin,
    Cos,
    Sec,
    Csc,
    Tan,
    Cot,
    Log,
    Arctan,
    Artanh,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Family {
    Exponential,
    Circular,
    Primitive,
}

impl Shape {
    fn of(ctx: &Ctx<'_>, function: FunctionId) -> Option<Shape> {
        for (builtin, shape) in [
            (B::Exp, Shape::Exp),
            (B::Log, Shape::Log),
            (B::Sin, Shape::Sin),
            (B::Cos, Shape::Cos),
            (B::Tan, Shape::Tan),
        ] {
            if function == builtin.id() {
                return Some(shape);
            }
        }
        for (name, shape) in [
            ("sinh", Shape::Sinh),
            ("cosh", Shape::Cosh),
            ("tanh", Shape::Tanh),
            ("coth", Shape::Coth),
            ("sech", Shape::Sech),
            ("csch", Shape::Csch),
            ("sec", Shape::Sec),
            ("csc", Shape::Csc),
            ("cot", Shape::Cot),
            ("arctan", Shape::Arctan),
            ("artanh", Shape::Artanh),
        ] {
            if Some(function) == ctx.registry().function(name) {
                return Some(shape);
            }
        }
        None
    }

    fn family(self) -> Family {
        match self {
            Shape::Exp
            | Shape::Sinh
            | Shape::Cosh
            | Shape::Tanh
            | Shape::Coth
            | Shape::Sech
            | Shape::Csch => Family::Exponential,
            Shape::Sin | Shape::Cos | Shape::Sec | Shape::Csc | Shape::Tan | Shape::Cot => {
                Family::Circular
            }
            Shape::Log | Shape::Arctan | Shape::Artanh => Family::Primitive,
        }
    }

    /// Rational in the tangent of half the argument only.
    fn needs_half(self) -> bool {
        matches!(self, Shape::Sin | Shape::Cos | Shape::Sec | Shape::Csc)
    }
}

struct Head {
    call: Expr,
    shape: Shape,
    group: usize,
    /// The argument (half of it, if the shape needs that) is this multiple
    /// of the group's.
    multiple: i64,
}

struct Group {
    family: Family,
    /// The group's argument is `factor · argument`.
    argument: Expr,
    factor: Rational,
    /// Some member is a sine or a cosine: answers are written in those.
    circle: bool,
}

/// The function calls of an integrand in order of nesting, and their
/// generators in the same order.
pub(super) struct Plan {
    heads: Vec<Head>,
    groups: Vec<Group>,
    pub(super) letters: Vec<Expr>,
}

/// How a generator is written in the answer.
pub(super) enum Symbol {
    Plain(Expr),
    /// `tan(angle)`.
    Tangent {
        angle: Expr,
    },
    /// `tan(angle)`, written in the sine and cosine of `2 · angle`. The
    /// cosine takes the variable of the tangent, the sine this one.
    Circle {
        angle: Expr,
        sine: usize,
    },
}

impl Plan {
    /// Variables of the field: the integration variable, one for each
    /// group, one more for the sine of each circle, and the letters.
    pub(super) fn variables(&self) -> usize {
        self.first_letter() + self.letters.len()
    }

    pub(super) fn first_letter(&self) -> usize {
        1 + self.groups.len() + self.groups.iter().filter(|g| g.circle).count()
    }

    pub(super) fn letter_names(&self, ctx: &Ctx<'_>) -> Result<Vec<String>, Error> {
        self.letters
            .iter()
            .enumerate()
            .map(|(i, &letter)| {
                Ok(match ctx.view(letter)? {
                    NodeView::Symbol(id) => match ctx.symbol_definition(id)?.name {
                        "" => format!("c{}", i + 1),
                        name => name.to_string(),
                    },
                    _ => return Err(crate::internal("a letter is a symbol")),
                })
            })
            .collect()
    }
}

/// Calls inside others come first. False if a part has no reading.
fn collect(
    ctx: &Ctx<'_>,
    dependence: &mut Dependence,
    e: Expr,
    seen: &mut IdMap<Expr, bool>,
    heads: &mut Vec<(Expr, Shape, Expr)>,
    letters: &mut Vec<Expr>,
) -> Result<bool, Error> {
    if let Some(&known) = seen.get(&e) {
        return Ok(known);
    }
    ctx.check()?;
    let readable = match ctx.view(e)? {
        NodeView::Integer(_) | NodeView::Rational(_) => true,
        _ if e == dependence.variable() => true,
        NodeView::Symbol(_) => {
            letters.push(e);
            true
        }
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() || function == B::Multiply.id() => {
            let mut all = true;
            for &argument in arguments {
                all = all && collect(ctx, dependence, argument, seen, heads, letters)?;
            }
            all
        }
        NodeView::Call {
            function,
            arguments: &[base, exponent],
        } if function == B::Power.id()
            && reading::integer_exponent(ctx, exponent)?
                .is_some_and(|n| n.unsigned_abs() <= LARGEST_MULTIPLE as u64) =>
        {
            collect(ctx, dependence, base, seen, heads, letters)?
        }
        // Other constants would need a proof of independence.
        _ if !dependence.mentions(ctx, e)? => false,
        NodeView::Call {
            function,
            arguments: &[argument],
        } => match Shape::of(ctx, function) {
            Some(shape) => {
                let argument = if shape == Shape::Log {
                    real_magnitude(ctx, argument)?.unwrap_or(argument)
                } else {
                    argument
                };
                let all = collect(ctx, dependence, argument, seen, heads, letters)?;
                if all {
                    heads.push((e, shape, argument));
                }
                all
            }
            None => false,
        },
        _ => false,
    };
    seen.insert(e, readable);
    Ok(readable)
}

/// `log(|u|)` has the derivative of `log(u)` for real `u`.
fn real_magnitude(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Expr>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments: &[inner],
        } if function == B::Magnitude.id()
            && ctx
                .facts(inner)?
                .domain
                .standard
                .contains(StandardDomain::REALS) =>
        {
            Some(inner)
        }
        _ => None,
    })
}

/// Field values of expressions whose calls have known values.
struct Values<'a, 'c, 'w> {
    k: &'a K<'c, 'w>,
    known: IdMap<Expr, F>,
}

impl Values<'_, '_, '_> {
    fn read(&mut self, e: Expr) -> Outcome<F> {
        if let Some(value) = self.known.get(&e) {
            return Ok(value.clone());
        }
        let k = self.k;
        k.check()?;
        let value = match k.ctx.view(e)? {
            NodeView::Integer(n) => k.rational(&Rational::from_integer(n.clone())),
            NodeView::Rational(q) => k.rational(q),
            NodeView::Call {
                function,
                arguments,
            } if function == B::Add.id() => {
                let mut sum = k.zero();
                for &argument in arguments {
                    sum = k.add(&sum, &self.read(argument)?)?;
                }
                sum
            }
            NodeView::Call {
                function,
                arguments,
            } if function == B::Multiply.id() => {
                let mut product = k.one();
                for &argument in arguments {
                    product = k.multiply(&product, &self.read(argument)?)?;
                }
                product
            }
            NodeView::Call {
                function,
                arguments: &[base, exponent],
            } if function == B::Power.id() => {
                let Some(n) = reading::integer_exponent(k.ctx, exponent)? else {
                    return Err(Stop::Unsupported);
                };
                let base = self.read(base)?;
                power(k, &base, n)?
            }
            _ => return Err(Stop::Unsupported),
        };
        self.known.insert(e, value.clone());
        Ok(value)
    }
}

/// An integer power; a negative one of zero is not a field element.
fn power(k: &K<'_, '_>, base: &F, n: i64) -> Outcome<F> {
    if n < 0 && k.is_zero(base) {
        return Err(Stop::Unsupported);
    }
    let base = if n < 0 {
        k.inverse(base)?
    } else {
        base.clone()
    };
    let mut value = k.one();
    for _ in 0..n.unsigned_abs() {
        value = k.multiply(&value, &base)?;
    }
    Ok(value)
}

fn greatest_common_divisor(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// The greatest `g` such that every value is an integer multiple of it.
fn common_measure(values: &[Rational]) -> Option<(u64, u64)> {
    let mut numerator = 0u64;
    let mut denominator = 1u64;
    for value in values {
        let n = value.numerator().to_i64()?.unsigned_abs();
        let d = value.denominator().to_i64()?.unsigned_abs();
        numerator = greatest_common_divisor(numerator, n);
        denominator = (denominator / greatest_common_divisor(denominator, d)).checked_mul(d)?;
    }
    (numerator > 0).then_some((numerator, denominator))
}

pub(super) fn plan(b: &Builder<'_, '_>, e: Expr) -> Outcome<Option<Plan>> {
    let ctx = b.ctx;
    let mut dependence = Dependence::new(b.variable);
    let mut calls = Vec::new();
    let mut letters = Vec::new();
    let mut seen = IdMap::default();
    if !collect(ctx, &mut dependence, e, &mut seen, &mut calls, &mut letters)?
        || letters.len() > MOST_LETTERS
        || calls.len() > 4 * MOST_GENERATORS
    {
        return Ok(None);
    }
    // Compare the arguments with every call as its own indeterminate.
    let k = &K::new(ctx, calls.len() + 1 + letters.len());
    let mut values = Values {
        k,
        known: IdMap::default(),
    };
    values.known.insert(b.variable, k.parameter(0)?);
    for (i, &letter) in letters.iter().enumerate() {
        values
            .known
            .insert(letter, k.parameter(calls.len() + 1 + i)?);
    }
    // Each group: its family, the first argument, and for each member the
    // position of its head and its ratio to the first argument.
    let mut found = Vec::<(Family, Expr, F, Vec<(usize, Rational)>)>::new();
    let half = Rational::new(Integer::ONE, Integer::from_i64(2), ctx.run()).map_err(Error::from)?;
    for (i, &(call, shape, argument)) in calls.iter().enumerate() {
        let value = values.read(argument)?;
        values.known.insert(call, k.parameter(i + 1)?);
        let family = shape.family();
        if k.is_zero(&value) {
            return Ok(None);
        }
        let weight = |ratio: Rational| -> Result<Rational, Error> {
            Ok(if shape.needs_half() {
                ratio.multiply(&half, ctx.run())?
            } else {
                ratio
            })
        };
        let mut placed = false;
        if family != Family::Primitive {
            for (other, _, first, members) in &mut found {
                if *other == family
                    && let Some(ratio) = k.as_rational(&k.divide(&value, first)?)
                {
                    members.push((i, weight(ratio)?));
                    placed = true;
                    break;
                }
            }
        }
        if !placed {
            found.push((family, argument, value, vec![(i, weight(Rational::ONE)?)]));
        }
    }
    if found.len() > MOST_GENERATORS {
        return Ok(None);
    }
    let mut heads = Vec::with_capacity(calls.len());
    let mut groups = Vec::with_capacity(found.len());
    for (group, (family, argument, _, members)) in found.into_iter().enumerate() {
        let ratios: Vec<_> = members.iter().map(|(_, r)| r.clone()).collect();
        let Some((n, d)) = common_measure(&ratios) else {
            return Ok(None);
        };
        let (Ok(n), Ok(d)) = (i64::try_from(n), i64::try_from(d)) else {
            return Ok(None);
        };
        let factor = Rational::new(Integer::from_i64(n), Integer::from_i64(d), ctx.run())
            .map_err(Error::from)?;
        let mut circle = false;
        for (i, ratio) in members {
            let (call, shape, _) = calls[i];
            let multiple = ratio.divide(&factor, ctx.run()).map_err(Error::from)?;
            let Some(multiple) = multiple
                .numerator()
                .to_i64()
                .filter(|m| m.abs() <= LARGEST_MULTIPLE)
            else {
                return Ok(None);
            };
            circle |= shape.needs_half();
            heads.push((
                i,
                Head {
                    call,
                    shape,
                    group,
                    multiple,
                },
            ));
        }
        groups.push(Group {
            family,
            argument,
            factor,
            circle,
        });
    }
    heads.sort_by_key(|(i, _)| *i);
    Ok(Some(Plan {
        heads: heads.into_iter().map(|(_, head)| head).collect(),
        groups,
        letters,
    }))
}

/// The integrand, its tower, and how to write each generator.
pub(super) struct Reading<'a, 'c, 'w> {
    pub(super) tower: Tower<'a, K<'c, 'w>>,
    pub(super) symbols: Vec<Symbol>,
    pub(super) value: F,
}

pub(super) fn read<'a, 'c, 'w>(
    b: &Builder<'_, '_>,
    k: &'a K<'c, 'w>,
    letters: &'a Letters,
    plan: &Plan,
    e: Expr,
) -> Outcome<Reading<'a, 'c, 'w>> {
    let mut values = Values {
        k,
        known: IdMap::default(),
    };
    values.known.insert(b.variable, k.parameter(0)?);
    for (i, &letter) in plan.letters.iter().enumerate() {
        values.known.insert(letter, k.parameter(letters.first + i)?);
    }
    let mut tower = Tower {
        field: k,
        generators: vec![Generator {
            kind: Kind::Primitive,
            rate: k.one(),
            argument: None,
        }],
        letters,
    };
    let mut symbols = vec![Symbol::Plain(b.variable)];
    let mut sine = 1 + plan.groups.len();
    for head in &plan.heads {
        let axis = head.group + 1;
        let group = &plan.groups[head.group];
        if axis == tower.generators.len() {
            let argument = values.read(group.argument)?;
            let scaled = k.multiply(&argument, &k.rational(&group.factor))?;
            let rate = tower.derive(&scaled)?;
            let angle = || b.multiply(&[b.rational(&group.factor)?, group.argument]);
            let (generator, symbol) = match group.family {
                Family::Exponential => {
                    if !tower.combinations(axis, vec![rate.clone()])?.is_empty() {
                        return Err(Stop::Unsupported);
                    }
                    let kind = Kind::Exponential;
                    let call = b.function("exp", angle()?)?;
                    (
                        Generator {
                            kind,
                            rate,
                            argument: Some(scaled),
                        },
                        Symbol::Plain(call),
                    )
                }
                Family::Circular => {
                    // exp(2ⅈu) must be independent; `t` stands for ⅈ.
                    let value = P::monomial(k, rate.clone(), 1);
                    if !K::complex_combinations(&tower, axis, &[value])?.is_empty() {
                        return Err(Stop::Unsupported);
                    }
                    let kind = Kind::Tangent;
                    let angle = angle()?;
                    let symbol = if group.circle {
                        sine += 1;
                        Symbol::Circle {
                            angle,
                            sine: sine - 1,
                        }
                    } else {
                        Symbol::Tangent { angle }
                    };
                    (
                        Generator {
                            kind,
                            rate,
                            argument: Some(scaled),
                        },
                        symbol,
                    )
                }
                Family::Primitive => {
                    let rate = primitive_rate(k, head.shape, &argument, &rate)?;
                    let found = tower.solutions(axis, &k.zero(), std::slice::from_ref(&rate))?;
                    if found
                        .iter()
                        .any(|s| s.constants.iter().any(|c| !k.is_zero(c)))
                    {
                        return Err(Stop::Unsupported);
                    }
                    let kind = Kind::Primitive;
                    (
                        Generator {
                            kind,
                            rate,
                            argument: (head.shape == Shape::Log).then_some(argument),
                        },
                        Symbol::Plain(head.call),
                    )
                }
            };
            tower.generators.push(generator);
            symbols.push(symbol);
        } else if axis > tower.generators.len() {
            return Err(crate::internal("generators are out of order").into());
        }
        let value = head_value(k, head, &k.parameter(axis)?)?;
        values.known.insert(head.call, value);
    }
    let value = values.read(e)?;
    Ok(Reading {
        tower,
        symbols,
        value,
    })
}

/// The derivative of a logarithm or an inverse function of `u`, given `Du`.
fn primitive_rate(k: &K<'_, '_>, shape: Shape, u: &F, derivative: &F) -> Outcome<F> {
    let square = k.multiply(u, u)?;
    let denominator = match shape {
        Shape::Log => u.clone(),
        Shape::Arctan => k.add(&k.one(), &square)?,
        Shape::Artanh => k.subtract(&k.one(), &square)?,
        _ => return Err(crate::internal("not a primitive generator").into()),
    };
    if k.is_zero(&denominator) {
        return Err(Stop::Unsupported);
    }
    Ok(k.divide(derivative, &denominator)?)
}

/// A call in terms of its generator `t`.
fn head_value(k: &K<'_, '_>, head: &Head, t: &F) -> Outcome<F> {
    let (numerator, denominator) = match head.shape.family() {
        Family::Primitive => return Ok(t.clone()),
        Family::Exponential => {
            // z = exp(u): sinh u = (z² − 1)/(2z), cosh u = (z² + 1)/(2z).
            let z = power(k, t, head.multiple)?;
            if head.shape == Shape::Exp {
                return Ok(z);
            }
            let square = k.multiply(&z, &z)?;
            let sinh = k.subtract(&square, &k.one())?;
            let cosh = k.add(&square, &k.one())?;
            let double = k.multiply(&z, &k.integer(2)?)?;
            match head.shape {
                Shape::Sinh => (sinh, double),
                Shape::Csch => (double, sinh),
                Shape::Cosh => (cosh, double),
                Shape::Sech => (double, cosh),
                Shape::Tanh => (sinh, cosh),
                _ => (cosh, sinh),
            }
        }
        Family::Circular => {
            // (1 + ⅈt)ᵐ = r + ⅈs has the angle of tan(m v), t = tan(v).
            let (mut r, mut s) = (k.one(), k.zero());
            for _ in 0..head.multiple.unsigned_abs() {
                (r, s) = (
                    k.subtract(&r, &k.multiply(&s, t)?)?,
                    k.add(&s, &k.multiply(&r, t)?)?,
                );
            }
            if head.multiple < 0 {
                s = k.negate(&s)?;
            }
            let (rr, ss) = (k.multiply(&r, &r)?, k.multiply(&s, &s)?);
            let norm = k.add(&rr, &ss)?;
            let cosine = k.subtract(&rr, &ss)?;
            let sine = k.multiply(&k.multiply(&r, &s)?, &k.integer(2)?)?;
            match head.shape {
                Shape::Tan => (s, r),
                Shape::Cot => (r, s),
                Shape::Sin => (sine, norm),
                Shape::Csc => (norm, sine),
                Shape::Cos => (cosine, norm),
                _ => (norm, cosine),
            }
        }
    };
    if k.is_zero(&denominator) {
        return Err(Stop::Unsupported);
    }
    Ok(k.divide(&numerator, &denominator)?)
}

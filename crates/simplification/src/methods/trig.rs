//! `trig.matching`: the Pythagorean identities and their hyperbolic
//! counterparts, power reduction to double angles, `sin·cos` to a double
//! angle, and `sin/cos` to `tan`. These identities hold for complex
//! arguments. Cancellation retains the poles of eliminated reciprocals.

use verin_kernel::{BuiltinFunction, Error, ErrorKind, Expr, FunctionId, IdMap, NodeView, Value};

use super::Tools;
use crate::rewrite::{
    Rewrite, argument_of, arguments_of, call, factor_slice, factors, integer, power_parts, product,
    relation, sign, small_integer, sum,
};

pub(crate) fn matching(
    tools: &mut Tools<'_, '_>,
    node: Expr,
    _root: bool,
) -> Result<Option<Rewrite>, Error> {
    let NodeView::Call { function, .. } = tools.ctx.view(node)? else {
        return Ok(None);
    };
    if function == BuiltinFunction::Add.id() {
        if let Some(result) = paired_reciprocal_tangents(tools, node)? {
            return Ok(Some(result));
        }
        if let Some(result) = squared_linear_waves(tools, node)? {
            return Ok(Some(result));
        }
        squares(tools, node, true)
    } else if function == BuiltinFunction::Multiply.id() {
        products(tools, node, true)
    } else {
        Ok(None)
    }
}

/// Collect reciprocal tangents with a shared phase after a quarter-turn.
/// Use `1/tanh` rather than `coth`: the source also requires its tangent
/// to be defined, even when the reciprocal would be zero by continuation.
fn paired_reciprocal_tangents(
    tools: &mut Tools<'_, '_>,
    node: Expr,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let b = BuiltinFunction::Tan.id();
    let Some(terms) = arguments_of(ctx, node, BuiltinFunction::Add.id())? else {
        return Ok(None);
    };
    if !(2..=8).contains(&terms.len()) || tools.exploring {
        return Ok(None);
    }
    let mut waves = Vec::new();
    for (position, term) in terms.iter().enumerate() {
        let factors = factor_slice(ctx, term)?;
        for (j, &factor) in factors.iter().enumerate().take(8) {
            let (base, exp) = power_parts(ctx, factor)?;
            let Some(exp) = exp else { continue };
            if small_integer(ctx, exp)? != Some(-1) {
                continue;
            }
            let Some(angle) = argument_of(ctx, base, b)? else {
                continue;
            };
            let rest = [&factors[..j], &factors[j + 1..]].concat();
            waves.push((position, angle, factor, product(ctx, &rest)?));
            break;
        }
    }
    if waves.len() < 2 {
        return Ok(None);
    }
    let Some(tanh) = ctx.registry().function("tanh") else {
        return Ok(None);
    };
    let minus = integer(ctx, -1)?;
    let i = ctx.power(minus, crate::rewrite::half(ctx)?)?;
    let turns = [i, ctx.multiply(minus, i)?];
    let mut candidates = Vec::new();
    for &(j, angle, tan_inverse, coefficient) in &waves {
        for turn in turns {
            ctx.check()?;
            let rotated = ctx.multiply(turn, angle)?;
            let required = ctx.multiply(turn, coefficient)?;
            for &(k, other, _, scale) in &waves {
                if j == k
                    || !verin_checking::exact_simplification(ctx, scale, required)?
                    || !verin_checking::exact_simplification(ctx, other, rotated)?
                {
                    continue;
                }
                let output = (|| {
                    let tanh_inverse = ctx.power(call(ctx, tanh, &[angle])?, minus)?;
                    let paired = ctx.multiply(coefficient, ctx.add(tan_inverse, tanh_inverse)?)?;
                    let mut rest = terms.to_vec();
                    rest[j] = paired;
                    rest.remove(k);
                    sum(ctx, &rest)
                })();
                match output {
                    Ok(output) => candidates.push(Rewrite::new(output, &[])),
                    Err(e) if matches!(e.kind, ErrorKind::Undefined { .. }) => (),
                    Err(e) => return Err(e),
                }
            }
        }
    }
    // The Euler checker distinguishes the zero and pole of each reciprocal.
    if let Some(rewrite) = tools.best(node, candidates)?
        && verin_checking::checkers::exact_wave_identity(ctx, node, rewrite.output)?
    {
        return Ok(Some(rewrite));
    }
    Ok(None)
}

/// A quadratic in one circular coordinate may be affine, even when
/// written as several squared linear forms. Try a constant without
/// distributing first, then look for quadratic cancellation by expansion.
/// The independent checker reads the original squares in either case.
fn squared_linear_waves(tools: &mut Tools<'_, '_>, node: Expr) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let add = BuiltinFunction::Add.id();
    let power = BuiltinFunction::Power.id();
    let Some(terms) = arguments_of(ctx, node, add)? else {
        return Ok(None);
    };
    if !(2..=8).contains(&terms.len()) || tools.exploring {
        return Ok(None);
    }
    let mut binomial = false;
    let mut offset = false;
    for &term in terms {
        let mut square = term;
        if let Some(&[a, b]) = arguments_of(ctx, term, BuiltinFunction::Multiply.id())? {
            if crate::rewrite::is_number(ctx, a)? {
                square = b;
            } else if crate::rewrite::is_number(ctx, b)? {
                square = a;
            }
        }
        let Some(&[base, exponent]) = arguments_of(ctx, square, power)? else {
            return Ok(None);
        };
        if small_integer(ctx, exponent)? != Some(2) {
            return Ok(None);
        }
        if let Some(parts) = arguments_of(ctx, base, add)? {
            if !(2..=3).contains(&parts.len()) {
                return Ok(None);
            }
            binomial = true;
            for &part in parts {
                offset |= crate::rewrite::is_number(ctx, part)?;
            }
        }
    }
    if !binomial {
        return Ok(None);
    }
    let Some(output) = at_circle_origin(ctx, node, &mut 96)? else {
        return Ok(None);
    };
    if crate::rewrite::is_number(ctx, output)?
        && verin_checking::exact_simplification(ctx, node, output)?
    {
        return tools.best(node, vec![Rewrite::new(output, &[])]);
    }
    // A homogeneous quadratic cannot reduce to a nonconstant affine
    // expression; the cheap constant check already exhausted that case.
    if !offset {
        return Ok(None);
    }
    let expanded = match ctx.call_named("expand", &[Value::Expr(node)]) {
        Ok(Value::Expr(expanded)) => ctx.force(expanded)?,
        Ok(_) => return Ok(None),
        Err(err) if err.kind == ErrorKind::NotPolynomial => return Ok(None),
        Err(err) => return Err(err),
    };
    if expanded == node {
        return Ok(None);
    }
    let Some(proposal) = squares(tools, expanded, false)? else {
        return Ok(None);
    };
    if !verin_checking::exact_simplification(ctx, node, proposal.output)? {
        return Ok(None);
    }
    tools.best(node, vec![Rewrite::new(proposal.output, &[])])
}

fn at_circle_origin(
    ctx: &verin_kernel::Ctx<'_>,
    e: Expr,
    left: &mut usize,
) -> Result<Option<Expr>, Error> {
    let Some(rest) = left.checked_sub(1) else {
        return Ok(None);
    };
    *left = rest;
    if crate::rewrite::is_number(ctx, e)? {
        return Ok(Some(e));
    }
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    let b = function;
    if (b == BuiltinFunction::Sin.id() || b == BuiltinFunction::Cos.id()) && arguments.len() == 1 {
        return Ok(Some(integer(
            ctx,
            i64::from(b == BuiltinFunction::Cos.id()),
        )?));
    }
    if b == BuiltinFunction::Power.id()
        && let [base, exponent] = arguments
    {
        if small_integer(ctx, *exponent)? == Some(2) {
            return at_circle_origin(ctx, *base, left)?
                .map(|x| ctx.power(x, *exponent))
                .transpose();
        }
        if *exponent == crate::rewrite::half(ctx)? && crate::rewrite::is_number(ctx, *base)? {
            return Ok(Some(e));
        }
        return Ok(None);
    }
    if (b != BuiltinFunction::Add.id() && b != BuiltinFunction::Multiply.id())
        || arguments.len() > 8
    {
        return Ok(None);
    }
    let mut parts = Vec::with_capacity(arguments.len());
    for &argument in arguments {
        let Some(part) = at_circle_origin(ctx, argument, left)? else {
            return Ok(None);
        };
        parts.push(part);
    }
    Ok(Some(ctx.construct(function, &parts)?))
}

/// The four functions whose squares are related.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Sin,
    Cos,
    Sinh,
    Cosh,
}

impl Kind {
    fn function(self, tools: &Tools<'_, '_>) -> Option<FunctionId> {
        match self {
            Kind::Sin => Some(BuiltinFunction::Sin.id()),
            Kind::Cos => Some(BuiltinFunction::Cos.id()),
            Kind::Sinh => tools.sinh,
            Kind::Cosh => tools.cosh,
        }
    }

    /// The other function of `cos² + sin² = 1` or `cosh² − sinh² = 1`.
    fn partner(self) -> Kind {
        match self {
            Kind::Sin => Kind::Cos,
            Kind::Cos => Kind::Sin,
            Kind::Sinh => Kind::Cosh,
            Kind::Cosh => Kind::Sinh,
        }
    }

    fn hyperbolic(self) -> bool {
        matches!(self, Kind::Sinh | Kind::Cosh)
    }
}

const KINDS: [Kind; 4] = [Kind::Sin, Kind::Cos, Kind::Sinh, Kind::Cosh];

/// `(kind, argument, exponent)` when `factor` is `f(u)^n` for one of the
/// four functions and an integer `n` (1 for `f(u)` itself).
fn read_factor(tools: &Tools<'_, '_>, factor: Expr) -> Result<Option<(Kind, Expr, i64)>, Error> {
    let ctx = tools.ctx;
    let view = ctx.view(factor)?;
    let (base, exponent) = match view {
        NodeView::Call {
            function,
            arguments: [base, exponent],
        } if function == BuiltinFunction::Power.id() => {
            let Some(n) = small_integer(ctx, *exponent)? else {
                return Ok(None);
            };
            (ctx.view(*base)?, n)
        }
        _ => (view, 1),
    };
    if let NodeView::Call {
        function,
        arguments: [u],
    } = base
    {
        for kind in KINDS {
            if kind.function(tools) == Some(function) {
                return Ok(Some((kind, *u, exponent)));
            }
        }
    }
    Ok(None)
}

/// In a sum: rewrite every even power of `sin u` through `cos u` (and the
/// reverse, and both through `cos 2u`), keeping the smallest result.
pub(super) fn squares(
    tools: &mut Tools<'_, '_>,
    node: Expr,
    hyperbolic: bool,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let list = arguments_of(ctx, node, BuiltinFunction::Add.id())?
        .unwrap_or_else(|| std::slice::from_ref(&node));
    // The arguments with an even power of one of the functions, first seen first.
    let mut arguments: Vec<(bool, Expr)> = Vec::new();
    let mut cubic_angle = None;
    for (i, &term) in list.iter().enumerate() {
        super::checkpoint(ctx, i)?;
        let factors = factor_slice(ctx, &term)?;
        for (j, &factor) in factors.iter().enumerate() {
            super::checkpoint(ctx, j)?;
            if let Some((kind, u, n)) = read_factor(tools, factor)?
                && (hyperbolic || !kind.hyperbolic())
                && n >= 2
            {
                if n % 2 == 0 && !arguments.contains(&(kind.hyperbolic(), u)) {
                    arguments.push((kind.hyperbolic(), u));
                }
                if n == 3 && !kind.hyperbolic() && list.len() <= 8 && factors.len() <= 4 {
                    for &partner in factors {
                        if let Some((other, v, 1)) = read_factor(tools, partner)?
                            && other != kind
                            && !other.hyperbolic()
                            && u == v
                        {
                            cubic_angle = Some(u);
                            break;
                        }
                    }
                }
            }
        }
    }
    let mut candidates = tangent_squares(tools, list)?;
    if let Some(u) = cubic_angle
        && let Some(output) = substitute(tools, list, Kind::Sin, u, Substitution::HalfProduct)?
    {
        candidates.push(Rewrite::new(
            output,
            &[
                "Verin.Rules.simplifySinSquareHalf",
                "Verin.Rules.simplifyCosSquareHalf",
                "Verin.Rules.simplifySinCos",
            ],
        ));
    }
    for (hyperbolic, u) in arguments {
        let substitutions: &[(Kind, Substitution, &'static str)] = if hyperbolic {
            &[
                (
                    Kind::Sinh,
                    Substitution::Square,
                    "Verin.Rules.simplifySinhSquare",
                ),
                (
                    Kind::Cosh,
                    Substitution::Square,
                    "Verin.Rules.simplifyCoshSquare",
                ),
            ]
        } else {
            &[
                (
                    Kind::Sin,
                    Substitution::Square,
                    "Verin.Rules.simplifySinSquare",
                ),
                (
                    Kind::Cos,
                    Substitution::Square,
                    "Verin.Rules.simplifyCosSquare",
                ),
                (
                    Kind::Sin,
                    Substitution::Half,
                    "Verin.Rules.simplifySinSquareHalf",
                ),
            ]
        };
        for &(kind, substitution, theorem) in substitutions {
            if let Some(output) = substitute(tools, list, kind, u, substitution)? {
                let mut theorems = vec![theorem];
                if substitution == Substitution::Half {
                    theorems.push("Verin.Rules.simplifyCosSquareHalf");
                }
                candidates.push(Rewrite::new(output, &theorems));
            }
        }
    }
    tools.best(node, candidates)
}

/// Contract `c·tan(u)² + c` and `c·tan(u)² − c/cos(u)²`. The latter
/// becomes `−c` only where the original cosine denominator is nonzero.
fn tangent_squares(tools: &Tools<'_, '_>, list: &[Expr]) -> Result<Vec<Rewrite>, Error> {
    use BuiltinFunction as B;

    let ctx = tools.ctx;
    let mut indices = None;
    let mut candidates = Vec::new();
    for (i, &term) in list.iter().enumerate() {
        super::checkpoint(ctx, i)?;
        let factors = factor_slice(ctx, &term)?;
        for (j, &factor) in factors.iter().enumerate() {
            super::checkpoint(ctx, j)?;
            let (base, exponent) = power_parts(ctx, factor)?;
            let Some(exponent) = exponent else { continue };
            if small_integer(ctx, exponent)? != Some(2) {
                continue;
            }
            let Some(u) = argument_of(ctx, base, B::Tan.id())? else {
                continue;
            };
            if indices.is_none() {
                let mut table = IdMap::default();
                for (k, &term) in list.iter().enumerate() {
                    super::checkpoint(ctx, k)?;
                    table.insert(term, k);
                }
                indices = Some(table);
            }
            let table = indices.as_ref().unwrap();
            let mut coefficient_parts = factors.to_vec();
            coefficient_parts.remove(j);
            let c = product(ctx, &coefficient_parts)?;
            if !ctx.facts(c)?.is_finite_scalar() {
                continue;
            }
            let cosine = ctx.construct_builtin(B::Cos, &[u])?;
            let secant_square = ctx.power(cosine, integer(ctx, -2)?)?;
            let minus_c = ctx.multiply(integer(ctx, -1)?, c)?;
            let scaled_secant = ctx.multiply(c, secant_square)?;
            let negative_secant = ctx.multiply(minus_c, secant_square)?;
            for (partner, value, removes_pole) in
                [(c, scaled_secant, false), (negative_secant, minus_c, true)]
            {
                let Some(&k) = table.get(&partner).filter(|&&k| k != i) else {
                    continue;
                };
                let mut out = list.to_vec();
                out[i] = value;
                out.remove(k);
                let mut output = sum(ctx, &out)?;
                if removes_pole && !sign(ctx, cosine)?.nonzero {
                    let condition = relation(ctx, B::NotEqual, cosine, integer(ctx, 0)?)?;
                    output = ctx.guarded(output, &[condition])?;
                }
                candidates.push(Rewrite::new(output, &["Verin.Rules.simplifyTanSquare"]));
            }
        }
    }
    Ok(candidates)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Substitution {
    /// `sin² = 1 − cos²` (and the hyperbolic forms), any even power.
    Square,
    /// `sin² = (1 − cos 2u)/2` and `cos² = (1 + cos 2u)/2`, squares only.
    Half,
    /// Split squared factors of a cubic harmonic, then contract the
    /// products before collecting across the enclosing sum.
    HalfProduct,
}

/// The sum with the substitution made in every term, each changed term
/// multiplied out; `None` when nothing changed.
fn substitute(
    tools: &mut Tools<'_, '_>,
    list: &[Expr],
    kind: Kind,
    u: Expr,
    substitution: Substitution,
) -> Result<Option<Expr>, Error> {
    let ctx = tools.ctx;
    let mut changed = false;
    let mut out = Vec::with_capacity(list.len() + 2);
    for (i, &term) in list.iter().enumerate() {
        super::checkpoint(ctx, i)?;
        let parts = factors(ctx, term)?;
        let mut replacement: Option<Vec<Expr>> = None;
        let mut rest = Vec::with_capacity(parts.len());
        for (j, &factor) in parts.iter().enumerate() {
            super::checkpoint(ctx, j)?;
            if replacement.is_none()
                && let Some((k, v, n)) = read_factor(tools, factor)?
                && v == u
                && n >= 2
            {
                let circular = matches!(k, Kind::Sin | Kind::Cos);
                let wanted = match substitution {
                    Substitution::Square => {
                        k == kind
                            && n % 2 == 0
                            && n / 2 <= MAXIMUM_SQUARES
                            && k.partner().function(tools).is_some()
                    }
                    Substitution::Half => circular && n == 2,
                    Substitution::HalfProduct => circular && matches!(n, 2 | 3),
                };
                if wanted {
                    replacement = Some(match substitution {
                        Substitution::Square => square_expansion(tools, k, u, n / 2)?,
                        Substitution::Half | Substitution::HalfProduct => half_angle(tools, k, u)?,
                    });
                    if n == 3 {
                        let (base, _) = power_parts(ctx, factor)?;
                        rest.push(base);
                    }
                    continue;
                }
            }
            rest.push(factor);
        }
        match replacement {
            Some(summands) => {
                changed = true;
                let rest = product(ctx, &rest)?;
                for summand in summands {
                    let mut result = ctx.multiply(rest, summand)?;
                    if substitution == Substitution::HalfProduct {
                        // At most two successive product doublings arise
                        // from a squared factor and its original partner.
                        for _ in 0..2 {
                            let Some(step) = products(tools, result, false)? else {
                                break;
                            };
                            if step
                                .theorems
                                .iter()
                                .any(|cite| cite.0 == "Verin.Rules.simplifyTan")
                            {
                                break;
                            }
                            result = step.output;
                        }
                    }
                    out.push(result);
                }
            }
            None => out.push(term),
        }
    }
    if !changed {
        return Ok(None);
    }
    Ok(Some(sum(ctx, &out)?))
}

/// The largest `k` for which `f(u)^(2k)` is multiplied out. The result has
/// `k + 1` terms, and up to here the binomial recurrence fits in 64 bits.
const MAXIMUM_SQUARES: i64 = 60;

/// The terms of `f(u)^(2k)` written through the other function:
/// `(1 − cos²u)^k` for `sin`, `(1 − sin²u)^k` for `cos`, `(cosh²u − 1)^k`
/// for `sinh`, `(1 + sinh²u)^k` for `cosh`, multiplied out.
fn square_expansion(
    tools: &mut Tools<'_, '_>,
    kind: Kind,
    u: Expr,
    k: i64,
) -> Result<Vec<Expr>, Error> {
    let ctx = tools.ctx;
    let (sign_of_square, sign_of_one): (i64, i64) = match kind {
        Kind::Sin | Kind::Cos => (-1, 1),
        Kind::Sinh => (1, -1),
        Kind::Cosh => (1, 1),
    };
    let Some(function) = kind.partner().function(tools) else {
        return Ok(Vec::new());
    };
    let value = call(ctx, function, &[u])?;
    // Σ_j C(k, j) (s·g²)^j (o)^(k−j).
    let mut out = Vec::with_capacity(k as usize + 1);
    let mut binomial: i64 = 1;
    for j in 0..=k {
        let coefficient = binomial * sign_of_square.pow(j as u32) * sign_of_one.pow((k - j) as u32);
        let power = ctx.power(value, integer(ctx, 2 * j)?)?;
        out.push(ctx.multiply(integer(ctx, coefficient)?, power)?);
        binomial = binomial * (k - j) / (j + 1);
    }
    Ok(out)
}

/// `sin²u = 1/2 − cos(2u)/2`, `cos²u = 1/2 + cos(2u)/2`, as terms.
fn half_angle(tools: &mut Tools<'_, '_>, kind: Kind, u: Expr) -> Result<Vec<Expr>, Error> {
    let ctx = tools.ctx;
    let half = crate::rewrite::half(ctx)?;
    let double = ctx.multiply(integer(ctx, 2)?, u)?;
    let cos_double = call(ctx, BuiltinFunction::Cos.id(), &[double])?;
    let sign = if kind == Kind::Sin { -1 } else { 1 };
    let term = ctx.multiply(ctx.multiply(half, integer(ctx, sign)?)?, cos_double)?;
    Ok(vec![half, term])
}

/// In a product: `sin u · cos u` to `sin(2u)/2` (and the hyperbolic
/// form), and `sin u · cos(u)⁻¹` to `tan u`.
pub(super) fn products(
    tools: &mut Tools<'_, '_>,
    node: Expr,
    hyperbolic: bool,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let parts = factor_slice(ctx, &node)?;
    // Nontrigonometric products are frequent. Allocate the indexed factor
    // readings only once a wave is found.
    let mut read = Vec::new();
    let mut conjugates = Vec::new();
    for (i, &factor) in parts.iter().enumerate() {
        super::checkpoint(ctx, i)?;
        let item = read_factor(tools, factor)?;
        if item.is_none()
            && let Some((kind, angle, offset)) = unit_wave_binomial(ctx, factor, hyperbolic)?
        {
            conjugates.push((i, kind, angle, offset));
        }
        if read.is_empty() {
            if item.is_none() {
                continue;
            }
            read.reserve(parts.len());
            read.resize(i, None);
        }
        read.push(item);
    }
    let mut candidates = Vec::new();
    if let Some(rewrite) = contract_conjugates(tools, parts, &conjugates)? {
        candidates.push(rewrite);
    }
    if hyperbolic && let Some(rewrite) = cancel_double_angle(tools, parts, &read)? {
        // The cost of a constant is already minimal. In particular, don't
        // send sums of independent reduced quotients to a global normalizer.
        if tools.measure.is_default() && tools.size(rewrite.output)? == 0 {
            return Ok(Some(rewrite));
        }
        candidates.push(rewrite);
    }
    for (i, first) in read.iter().enumerate() {
        super::checkpoint(ctx, i)?;
        let Some((kind, u, a)) = *first else { continue };
        let partner = match kind {
            Kind::Sin => Kind::Cos,
            Kind::Sinh if hyperbolic => Kind::Cosh,
            _ => continue,
        };
        let Some(j) = read
            .iter()
            .position(|other| matches!(other, Some((k, v, _)) if *k == partner && *v == u))
        else {
            continue;
        };
        let Some((_, _, b)) = read[j] else { continue };
        let (Some(f), Some(g)) = (kind.function(tools), partner.function(tools)) else {
            continue;
        };
        let rebuild = |a2: i64, b2: i64, extra: &[Expr]| -> Result<Expr, Error> {
            let mut out = Vec::with_capacity(parts.len() + 2);
            for (index, &factor) in parts.iter().enumerate() {
                super::checkpoint(ctx, index)?;
                if index == i {
                    out.push(ctx.power(call(ctx, f, &[u])?, integer(ctx, a2)?)?);
                } else if index == j {
                    out.push(ctx.power(call(ctx, g, &[u])?, integer(ctx, b2)?)?);
                } else {
                    out.push(factor);
                }
            }
            out.extend_from_slice(extra);
            product(ctx, &out)
        };
        if a >= 1 && b >= 1 {
            let half = crate::rewrite::half(ctx)?;
            let double = call(ctx, f, &[ctx.multiply(integer(ctx, 2)?, u)?])?;
            let theorem = if kind == Kind::Sin {
                "Verin.Rules.simplifySinCos"
            } else {
                "Verin.Rules.simplifySinhCosh"
            };
            candidates.push(Rewrite::new(
                rebuild(a - 1, b - 1, &[half, double])?,
                &[theorem],
            ));
        }
        if kind == Kind::Sin && a >= 1 && b <= -1 {
            let m = a.min(b.saturating_neg());
            let tan = call(ctx, BuiltinFunction::Tan.id(), &[u])?;
            let tan = ctx.power(tan, integer(ctx, m)?)?;
            candidates.push(Rewrite::new(
                rebuild(a - m, b + m, &[tan])?,
                &["Verin.Rules.simplifyTan"],
            ));
        }
    }
    tools.best(node, candidates)
}

/// `(w-1)(w+1)` contracts directly, without distributing a product or
/// expanding the other factors. Circular and hyperbolic signs differ.
fn unit_wave_binomial(
    ctx: &verin_kernel::Ctx<'_>,
    part: Expr,
    hyperbolic: bool,
) -> Result<Option<(Kind, Expr, i64)>, Error> {
    let Some(&[constant, wave]) = arguments_of(ctx, part, BuiltinFunction::Add.id())? else {
        return Ok(None);
    };
    let Some(offset @ (-1 | 1)) = small_integer(ctx, constant)? else {
        return Ok(None);
    };
    let NodeView::Call {
        function,
        arguments: [angle],
    } = ctx.view(wave)?
    else {
        return Ok(None);
    };
    let kind = if function == BuiltinFunction::Cos.id() {
        Kind::Cos
    } else if function == BuiltinFunction::Sin.id() {
        Kind::Sin
    } else if hyperbolic && ctx.registry().function("cosh") == Some(function) {
        Kind::Cosh
    } else {
        return Ok(None);
    };
    Ok(Some((kind, *angle, offset)))
}

fn contract_conjugates(
    tools: &Tools<'_, '_>,
    parts: &[Expr],
    pairs: &[(usize, Kind, Expr, i64)],
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    for (row, &(i, kind, u, sign)) in pairs.iter().enumerate() {
        super::checkpoint(ctx, row)?;
        let Some(&(j, _, _, _)) = pairs[row + 1..]
            .iter()
            .find(|&&(_, k, v, s)| k == kind && u == v && s != sign)
        else {
            continue;
        };
        let other = match kind {
            Kind::Cos => Kind::Sin,
            Kind::Sin => Kind::Cos,
            Kind::Cosh => Kind::Sinh,
            _ => return Ok(None),
        };
        let Some(f) = other.function(tools) else {
            return Ok(None);
        };
        let wave = ctx.power(call(ctx, f, &[u])?, integer(ctx, 2)?)?;
        let mut out = parts.to_vec();
        // The factors that stay keep their order: matrices don't commute.
        out.remove(j);
        out[i] = if kind == Kind::Cosh {
            wave
        } else {
            ctx.multiply(integer(ctx, -1)?, wave)?
        };
        return Ok(Some(Rewrite::new(product(ctx, &out)?, &[])));
    }
    Ok(None)
}

/// In a fraction, expand a double angle only when the two factors it
/// exposes can cancel immediately. A cancelled reciprocal still owns its
/// original pole, independently of the other reciprocal.
fn cancel_double_angle(
    tools: &Tools<'_, '_>,
    factors: &[Expr],
    read: &[Option<(Kind, Expr, i64)>],
) -> Result<Option<Rewrite>, Error> {
    // Local factor matching; leave wide products to the general normalizer.
    if !(3..=16).contains(&read.len()) {
        return Ok(None);
    }
    let ctx = tools.ctx;
    for (i, &item) in read.iter().enumerate() {
        let Some((kind, double, n)) = item else {
            continue;
        };
        let (partner, theorem) = match kind {
            Kind::Sin if n > 0 => (Kind::Cos, "Verin.Rules.simplifySinCos"),
            Kind::Sinh if n > 0 => (Kind::Cosh, "Verin.Rules.simplifySinhCosh"),
            _ => continue,
        };
        let two = integer(ctx, 2)?;
        for (j, &first) in read.iter().enumerate() {
            let Some((k, angle, a)) = first else {
                continue;
            };
            if k != kind || a >= 0 || ctx.multiply(two, angle)? != double {
                continue;
            }
            for (l, &second) in read.iter().enumerate() {
                let Some((k, other, b)) = second else {
                    continue;
                };
                if k != partner || other != angle || b >= 0 {
                    continue;
                }
                let m = n.min(a.saturating_neg()).min(b.saturating_neg());
                let mut out = Vec::with_capacity(factors.len() + 1);
                let mut guards = Vec::with_capacity(2);
                for (index, &factor) in factors.iter().enumerate() {
                    let exponent = if index == i {
                        n - m
                    } else if index == j {
                        a + m
                    } else if index == l {
                        b + m
                    } else {
                        out.push(factor);
                        continue;
                    };
                    let (base, _) = power_parts(ctx, factor)?;
                    if exponent != 0 {
                        out.push(ctx.power(base, integer(ctx, exponent)?)?);
                    } else if index != i {
                        guards.push(relation(
                            ctx,
                            BuiltinFunction::NotEqual,
                            base,
                            integer(ctx, 0)?,
                        )?);
                    }
                }
                out.push(ctx.power(two, integer(ctx, m)?)?);
                let output = ctx.guarded(product(ctx, &out)?, &guards)?;
                return Ok(Some(Rewrite::new(output, &[theorem])));
            }
        }
    }
    Ok(None)
}

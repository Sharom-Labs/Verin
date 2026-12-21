//! Circular angle transformations from Fu's rule system. Additive rules
//! can cancel across terms; run them on the sum before comparing costs.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, FunctionId, NodeView};

use super::{Tools, trig};
use crate::rewrite::{
    Rewrite, argument_of, factors, integer, power_parts, product, small_integer, sum,
};

/// When matching is selected, it already tries the shared circular
/// product and square rules. Run Fu only where its extra contractions can
/// apply; in particular a sum of bare squares needs no second pass.
pub(super) fn applies(
    tools: &Tools<'_, '_>,
    head: FunctionId,
    terms: &[Expr],
) -> Result<bool, Error> {
    let ctx = tools.ctx;
    if head != B::Add.id() && head != B::Multiply.id() {
        // Expanding a lone call or power cannot shrink the default count.
        // An enclosing arithmetic tree can still use it as an intermediate.
        return Ok(!tools.measure.is_default()
            && (circular(head) || (head == B::Power.id() && wave_call(ctx, terms[0])?)));
    }
    if head == B::Multiply.id() && tools.matching_selected && terms.len() <= 3 {
        let mut sine = None;
        let mut cosine = None;
        let mut scalars_only = true;
        for &factor in terms {
            match ctx.view(factor)? {
                NodeView::Call {
                    function,
                    arguments: &[angle],
                } if function == B::Sin.id() => sine = Some(angle),
                NodeView::Call {
                    function,
                    arguments: &[angle],
                } if function == B::Cos.id() => cosine = Some(angle),
                NodeView::Integer(_) | NodeView::Rational(_) => {}
                _ => scalars_only = false,
            }
        }
        if scalars_only && sine.is_some() && sine == cosine && tools.measure.is_default() {
            // Matching already proposes the same double-angle result, with
            // its existing certificate. Fu has no other interaction here.
            return Ok(false);
        }
    }
    let mut suitable = 0;
    for &term in terms.iter().take(64) {
        let NodeView::Call {
            function,
            arguments,
        } = tools.ctx.view(term)?
        else {
            continue;
        };
        let factors = if function == B::Multiply.id() {
            arguments
        } else {
            std::slice::from_ref(&term)
        };
        for &factor in factors {
            if let NodeView::Call {
                function,
                arguments,
            } = tools.ctx.view(factor)?
                && (circular(function)
                    || (function == B::Power.id()
                        && (!tools.matching_selected
                            || small_integer(ctx, arguments[1])? == Some(3))
                        && wave_call(ctx, arguments[0])?))
            {
                suitable += 1;
                if suitable == 2 || !tools.matching_selected {
                    return Ok(true);
                }
                break;
            }
        }
    }
    Ok(false)
}

fn circular(head: FunctionId) -> bool {
    head == B::Sin.id() || head == B::Cos.id() || head == B::Tan.id()
}

fn wave_call(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(matches!(ctx.view(e)?, NodeView::Call { function, .. } if circular(function)))
}

pub(super) fn simplify(
    tools: &mut Tools<'_, '_>,
    node: Expr,
    _: bool,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(node)?
    else {
        return Ok(None);
    };
    let mut candidates = Vec::new();
    if function != B::Add.id() {
        if function == B::Multiply.id()
            && !tools.matching_selected
            && let Some(rewrite) = trig::products(tools, node, false)?
        {
            candidates.push(rewrite);
        }
        if candidates.is_empty() {
            super::fu_chains::propose(tools, node, &mut candidates)?;
        }
        return choose(tools, node, candidates);
    }
    if !tools.matching_selected
        && let Some(rewrite) = trig::squares(tools, node, false)?
    {
        candidates.push(rewrite);
    }
    if let Some(replacement) = super::fu_chains::tangent_sum(ctx, arguments)? {
        candidates.push(Rewrite::new(replacement, &[]));
        return choose(tools, node, candidates);
    }
    let pairs = arguments
        .iter()
        .take(64)
        .map(|&t| BinaryTerm::read(ctx, t))
        .collect::<Result<Vec<_>, _>>()?;
    let powers = arguments
        .iter()
        .take(64)
        .map(|&t| SinPower::read(ctx, t))
        .collect::<Result<Vec<_>, _>>()?;
    // This is a quadratic scan; keep it bounded for very wide sums.
    for (i, left) in pairs.iter().enumerate() {
        ctx.check()?;
        for (j, right) in pairs.iter().enumerate().skip(i + 1) {
            let fused = match (left, right) {
                (Some(left), Some(right)) => left.fuse(ctx, right)?,
                _ => match (powers[i], powers[j]) {
                    (Some(left), Some(right)) => left.fuse(ctx, right)?,
                    _ => None,
                },
            };
            if let Some(fused) = fused {
                let rest = arguments
                    .iter()
                    .enumerate()
                    .filter_map(|(k, &term)| (k != i && k != j).then_some(term));
                let terms: Vec<_> = rest.chain([fused]).collect();
                // These are entire-function identities. The existing Euler
                // coordinate checker checks the resulting chain when the
                // angles are affine; no additional Lean citation is claimed.
                candidates.push(Rewrite::new(sum(ctx, &terms)?, &[]));
            }
        }
    }
    // A direct contraction is already cheaper and avoids speculative
    // expansion on the usual angle-addition case.
    if candidates.is_empty() {
        super::fu_chains::propose(tools, node, &mut candidates)?;
    }
    choose(tools, node, candidates)
}

fn choose(
    tools: &mut Tools<'_, '_>,
    before: Expr,
    candidates: Vec<Rewrite>,
) -> Result<Option<Rewrite>, Error> {
    fn waves(ctx: &Ctx<'_>, e: Expr, left: &mut u64) -> Result<u64, Error> {
        if *left == 0 {
            return Ok(0);
        }
        *left -= 1;
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(e)?
        else {
            return Ok(0);
        };
        let mut n = u64::from([B::Sin, B::Cos, B::Tan].iter().any(|b| function == b.id()));
        for &arg in arguments {
            n += waves(ctx, arg, left)?;
        }
        Ok(n)
    }
    if candidates.is_empty() {
        return Ok(None);
    }
    let size = tools.size(before)?;
    let mut best = None;
    let mut score = (waves(tools.ctx, before, &mut 512)?, size);
    for candidate in candidates {
        let cost = tools.size(candidate.output)?;
        if cost >= size {
            continue;
        }
        let key = (waves(tools.ctx, candidate.output, &mut 512)?, cost);
        if key < score {
            score = key;
            best = Some(candidate);
        }
    }
    Ok(best)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Trig {
    Sin,
    Cos,
}

impl Trig {
    fn read(ctx: &Ctx<'_>, e: Expr) -> Result<Option<(Self, Expr)>, Error> {
        if let Some(u) = argument_of(ctx, e, B::Sin.id())? {
            Ok(Some((Self::Sin, u)))
        } else {
            Ok(argument_of(ctx, e, B::Cos.id())?.map(|u| (Self::Cos, u)))
        }
    }

    fn apply(self, ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
        ctx.construct_builtin(
            match self {
                Self::Sin => B::Sin,
                Self::Cos => B::Cos,
            },
            &[e],
        )
    }
}

struct BinaryTerm {
    first: (Trig, Expr),
    second: (Trig, Expr),
    scale: Expr,
}

impl BinaryTerm {
    fn read(ctx: &Ctx<'_>, term: Expr) -> Result<Option<Self>, Error> {
        let mut trig = Vec::new();
        let mut other = Vec::new();
        for factor in factors(ctx, term)? {
            if let Some(part) = Trig::read(ctx, factor)? {
                trig.push(part);
            } else {
                other.push(factor);
            }
        }
        let &[mut first, mut second] = trig.as_slice() else {
            return Ok(None);
        };
        if first.0 == Trig::Cos && second.0 == Trig::Sin {
            std::mem::swap(&mut first, &mut second);
        }
        Ok(Some(Self {
            first,
            second,
            scale: product(ctx, &other)?,
        }))
    }

    /// TR10i: contract an addition/subtraction formula without crossing a
    /// pole or a branch cut. Only identically equal or opposite prefactors
    /// combine, so this does not depend on any symbolic sign assumption.
    fn fuse(&self, ctx: &Ctx<'_>, other: &Self) -> Result<Option<Expr>, Error> {
        let (a, x) = self.first;
        let (b, y) = self.second;
        let (c, u) = other.first;
        let (d, v) = other.second;
        let same = self.scale == other.scale;
        let opposite = !same && ctx.multiply(integer(ctx, -1)?, self.scale)? == other.scale;
        if !same && !opposite {
            return Ok(None);
        }
        let subtract = |x, y| sum(ctx, &[x, ctx.multiply(integer(ctx, -1)?, y)?]);
        let (kind, angle, scale) = match (a, b, c, d) {
            (Trig::Sin, Trig::Cos, Trig::Sin, Trig::Cos) if x == v && y == u => (
                Trig::Sin,
                if same {
                    sum(ctx, &[x, y])?
                } else {
                    subtract(x, y)?
                },
                self.scale,
            ),
            (Trig::Cos, Trig::Cos, Trig::Sin, Trig::Sin)
                if (x == u && y == v) || (x == v && y == u) =>
            {
                (
                    Trig::Cos,
                    if same {
                        subtract(x, y)?
                    } else {
                        sum(ctx, &[x, y])?
                    },
                    self.scale,
                )
            }
            (Trig::Sin, Trig::Sin, Trig::Cos, Trig::Cos) => return other.fuse(ctx, self),
            _ => return Ok(None),
        };
        Ok(Some(ctx.multiply(scale, kind.apply(ctx, angle)?)?))
    }
}

#[derive(Clone, Copy)]
struct SinPower {
    angle: Expr,
    power: i64,
    coefficient: i64,
}

impl SinPower {
    fn read(ctx: &Ctx<'_>, term: Expr) -> Result<Option<Self>, Error> {
        let mut sin = None;
        let mut coefficient = 1;
        for factor in factors(ctx, term)? {
            if let Some(n) = small_integer(ctx, factor)? {
                coefficient = n;
                continue;
            }
            let (base, exponent) = power_parts(ctx, factor)?;
            let power = match exponent {
                None => 1,
                Some(n) if small_integer(ctx, n)? == Some(3) => 3,
                _ => return Ok(None),
            };
            let Some(angle) = argument_of(ctx, base, B::Sin.id())? else {
                return Ok(None);
            };
            if sin.replace((angle, power)).is_some() {
                return Ok(None);
            }
        }
        Ok(sin.map(|(angle, power)| Self {
            angle,
            power,
            coefficient,
        }))
    }

    fn fuse(self, ctx: &Ctx<'_>, other: Self) -> Result<Option<Expr>, Error> {
        if self.power == 3 && other.power == 1 {
            return other.fuse(ctx, self);
        }
        if self.power != 1
            || other.power != 3
            || self.angle != other.angle
            || self.coefficient % 3 != 0
        {
            return Ok(None);
        }
        let scale = self.coefficient / 3;
        if scale.checked_mul(-4) != Some(other.coefficient) {
            return Ok(None);
        }
        let angle = ctx.multiply(integer(ctx, 3)?, self.angle)?;
        Ok(Some(ctx.multiply(
            integer(ctx, scale)?,
            Trig::Sin.apply(ctx, angle)?,
        )?))
    }
}

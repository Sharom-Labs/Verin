//! Where a rule's theorem speaks: an OSR rule holds near every point near
//! which its pattern is defined in the registry's sense (V1-R-004,
//! `defined_pattern`). Verin's functions are defined on more (a real
//! variable's `log(x)` has complex values for `x < 0`), so an answer built
//! from a rule carries that region as guards: proved conditions are
//! dropped, and a condition proved false refuses the rule.
//!
//! "Defined near the point" asks for an open set, so closed domains give
//! strict conditions (`√u` needs `u > 0` over ℝ).

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, Integer, NodeView, StandardDomain, Truth};
use verin_osr::{Domain, Term};

use super::build::TermBuilder;

fn function(ctx: &Ctx<'_>, name: &str, argument: Expr) -> Result<Option<Expr>, Error> {
    match ctx.registry().function(name) {
        Some(f) => ctx.construct(f, &[argument]).map(Some),
        None => Ok(None),
    }
}

fn set(ctx: &Ctx<'_>, name: &str) -> Result<Option<Expr>, Error> {
    match ctx.registry().function(name) {
        Some(f) => ctx.construct(f, &[]).map(Some),
        None => Ok(None),
    }
}

/// `u` off the closed negative real axis, `¬(u ∈ NonpositiveReals)`.
fn off_cut(ctx: &Ctx<'_>, u: Expr) -> Result<Option<Expr>, Error> {
    let Some(nonpositive) = set(ctx, "NonpositiveReals")? else {
        return Ok(None);
    };
    let member = ctx.construct_builtin(BuiltinFunction::Element, &[u, nonpositive])?;
    ctx.construct_builtin(BuiltinFunction::Not, &[member])
        .map(Some)
}

/// The conditions under which every operation of `pattern` (built with the
/// match) is defined near the point, in `domain`; `None` when one is
/// proved false or has no Verin form.
pub(crate) fn conditions(
    builder: &TermBuilder<'_, '_, '_>,
    domain: Domain,
    pattern: &Term,
    fractional: bool,
    log_parts: bool,
) -> Result<Option<Vec<Expr>>, Error> {
    let mut found = Vec::new();
    if !collect(builder, domain, pattern, fractional, log_parts, &mut found)? {
        return Ok(None);
    }
    let ctx = builder.ctx;
    let mut kept = Vec::new();
    for condition in found {
        match verin_rewriting::decide_condition(ctx, condition)? {
            Truth::True => {}
            Truth::False => return Ok(None),
            Truth::Unknown | Truth::UnknownWith(_) => {
                if !kept.contains(&condition) {
                    kept.push(condition);
                }
            }
        }
    }
    if domain == Domain::Real && incompatible_square_bounds(ctx, &kept)? {
        return Ok(None);
    }
    Ok(Some(kept))
}

/// Refuse an empty real region when one guard puts `u` outside the open
/// unit interval and another requires `1 - u² > 0` (for example, an
/// inverse hyperbolic cosine paired with a reciprocal square root).
pub(super) fn incompatible_square_bounds(ctx: &Ctx<'_>, guards: &[Expr]) -> Result<bool, Error> {
    if guards.len() < 2 {
        return Ok(false);
    }
    let one = ctx.integer(Integer::ONE)?;
    let minus_one = ctx.integer(Integer::from_i64(-1))?;
    for &condition in guards {
        let NodeView::Call {
            function,
            arguments: &[left, right],
        } = ctx.view(condition)?
        else {
            continue;
        };
        let (greater, lesser) = if function == BuiltinFunction::Greater.id()
            || function == BuiltinFunction::GreaterOrEqual.id()
        {
            (left, right)
        } else if function == BuiltinFunction::Less.id()
            || function == BuiltinFunction::LessOrEqual.id()
        {
            (right, left)
        } else {
            continue;
        };
        let u = if lesser == one {
            greater
        } else if greater == minus_one {
            lesser
        } else {
            continue;
        };
        let square = ctx.power(u, ctx.integer(Integer::from_i64(2))?)?;
        let difference = ctx.add(one, ctx.multiply(minus_one, square)?)?;
        let zero = ctx.integer(Integer::ZERO)?;
        let positive = ctx.construct_builtin(BuiltinFunction::Greater, &[difference, zero])?;
        if guards.contains(&positive) {
            return Ok(true);
        }
    }
    Ok(false)
}

fn collect(
    builder: &TermBuilder<'_, '_, '_>,
    domain: Domain,
    term: &Term,
    fractional: bool,
    log_parts: bool,
    out: &mut Vec<Expr>,
) -> Result<bool, Error> {
    let Term::Apply(head, arguments) = term else {
        return Ok(true);
    };
    for argument in arguments {
        if !collect(builder, domain, argument, fractional, log_parts, out)? {
            return Ok(false);
        }
    }
    let ctx = builder.ctx;
    let mut none = |_: Expr, _: Expr| Ok(None);
    let mut built = Vec::with_capacity(arguments.len());
    for argument in arguments {
        match builder.build(argument, &mut none)? {
            Some(e) => built.push(e),
            None => return Ok(false),
        }
    }
    let zero = ctx.integer(Integer::ZERO)?;
    let one = ctx.integer(Integer::ONE)?;
    let minus_one = ctx.integer(Integer::from_i64(-1))?;
    let compare = |f: BuiltinFunction, a: Expr, b: Expr| ctx.construct_builtin(f, &[a, b]);
    let real = domain == Domain::Real;
    let mut push = |condition: Option<Expr>| -> bool {
        match condition {
            Some(c) => {
                out.push(c);
                true
            }
            None => false,
        }
    };
    let pushed = match (head.cd.as_str(), head.name.as_str(), built.as_slice()) {
        ("arith1", "power", [base, exponent]) => {
            // Provisional Verin semantics (not OSR). For mixed real
            // reductions the Regular lemma shifts integer powers as well:
            // require nonzero, not positivity, for those factors.
            if fractional {
                // Mixed complex formulas use cpow_const for every variable
                // exponent, even integer instances. The p=1 log factor in
                // the log-parts specialization is differentiated directly.
                if !real
                    && !matches!(arguments[1], Term::Integer(_))
                    && !(log_parts && matches!(&arguments[1],Term::Variable(v) if v=="p"))
                {
                    return Ok(push(off_cut(ctx, *base)?));
                }
                if !ctx
                    .facts(*exponent)?
                    .domain
                    .standard
                    .contains(StandardDomain::INTEGERS)
                {
                    return if real {
                        Ok(push(Some(compare(BuiltinFunction::Greater, *base, zero)?)))
                    } else {
                        Ok(push(off_cut(ctx, *base)?))
                    };
                }
                if real && !matches!(arguments[1], Term::Integer(_)) {
                    return Ok(push(Some(compare(BuiltinFunction::NotEqual, *base, zero)?)));
                }
            }
            let negative_possible =
                !matches!(ctx.view(*exponent)?, NodeView::Integer(k) if !k.is_negative());
            !negative_possible || push(Some(compare(BuiltinFunction::NotEqual, *base, zero)?))
        }
        ("transc1", "ln", [u]) if real => push(Some(compare(BuiltinFunction::Greater, *u, zero)?)),
        ("transc1", "ln", [u]) if fractional => push(off_cut(ctx, *u)?),
        ("transc1", "ln", [u]) => push(Some(compare(BuiltinFunction::NotEqual, *u, zero)?)),
        ("arith1", "root", [u, _]) if real => {
            push(Some(compare(BuiltinFunction::Greater, *u, zero)?))
        }
        ("arith1", "root", [u, _]) => push(off_cut(ctx, *u)?),
        ("transc1", "tan" | "sec", [u]) => {
            let c = function(ctx, "cos", *u)?;
            match c {
                Some(c) => push(Some(compare(BuiltinFunction::NotEqual, c, zero)?)),
                None => false,
            }
        }
        ("transc1", "cot" | "csc", [u]) => match function(ctx, "sin", *u)? {
            Some(s) => push(Some(compare(BuiltinFunction::NotEqual, s, zero)?)),
            None => false,
        },
        ("transc1", "coth" | "csch", [u]) => match function(ctx, "sinh", *u)? {
            Some(s) => push(Some(compare(BuiltinFunction::NotEqual, s, zero)?)),
            None => false,
        },
        ("transc1", "tanh" | "sech", [u]) if !real => match function(ctx, "cosh", *u)? {
            Some(c) => push(Some(compare(BuiltinFunction::NotEqual, c, zero)?)),
            None => false,
        },
        ("transc1", "arcsin" | "arccos" | "arctanh", [u]) if real => {
            push(Some(compare(BuiltinFunction::Greater, *u, minus_one)?))
                && push(Some(compare(BuiltinFunction::Less, *u, one)?))
        }
        ("transc1", "arccosh", [u]) if real => {
            push(Some(compare(BuiltinFunction::Greater, *u, one)?))
        }
        ("transc1", "arcsin" | "arccos", [u]) => {
            // 1 − u² off the closed negative axis.
            let square = ctx.power(*u, ctx.integer(Integer::from_i64(2))?)?;
            let difference = ctx.add(one, ctx.multiply(minus_one, square)?)?;
            push(off_cut(ctx, difference)?)
        }
        ("transc1", "arcsinh", [u]) if !real => {
            let square = ctx.power(*u, ctx.integer(Integer::from_i64(2))?)?;
            push(off_cut(ctx, ctx.add(one, square)?)?)
        }
        ("transc1", "arctanh", [u]) => {
            let plus = ctx.add(one, *u)?;
            let minus = ctx.add(one, ctx.multiply(minus_one, *u)?)?;
            push(off_cut(ctx, plus)?) && push(off_cut(ctx, minus)?)
        }
        ("transc1", "arctan", [u]) if !real => {
            let i = set(ctx, "I")?;
            match i {
                Some(i) => {
                    let minus_i = ctx.multiply(minus_one, i)?;
                    push(Some(compare(BuiltinFunction::NotEqual, *u, i)?))
                        && push(Some(compare(BuiltinFunction::NotEqual, *u, minus_i)?))
                }
                None => false,
            }
        }
        // Defined everywhere in the domain: sums, products, exp, sin, cos,
        // sinh, cosh, real tanh and sech, real arctan and arcsinh, abs.
        _ => true,
    };
    Ok(pushed)
}

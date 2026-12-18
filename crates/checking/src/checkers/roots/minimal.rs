//! An annihilator alone does not identify a factor. Check its remainder in
//! the defining quotient and exclude every other factor on a guaranteed
//! enclosure of the expression. No decision of equality by proximity.
use super::super::{
    boxes::ComplexBox,
    compare::boxed,
    evaluate::{Evaluation, Evaluator},
};
use super::{
    internal, irreducible, quotient,
    reading::{lower, read_expanded, read_lambda, upper},
    widen,
};
use cedar_arithmetic::{Ball, Rational};
use cedar_kernel::{Ctx, Error, ErrorKind, EvidenceLevel as Level, Expr, IdMap, NodeView, Value};
use cedar_polynomials::{ComplexBox as Area, IntegerPolynomial as Poly};

pub const KIND: &str = "algebraic_value";

/// `KIND` is also the checker's name.
pub(crate) const CHECKS: super::super::Checks = super::super::Checks {
    verified: true,
    operations: &[
        ("minimal_polynomial", KIND, Some(operation)),
        ("to_root", KIND, Some(operation)),
    ],
    certificates: &[(KIND, Some(|ctx, c| certificate(ctx, &c.payload)))],
};
const BITS: [u64; 8] = [48, 96, 192, 384, 768, 1536, 3072, 6144];

fn enclosure(ctx: &Ctx<'_>, e: Expr, bits: u64) -> Result<Option<ComplexBox>, Error> {
    let point = IdMap::default();
    let mut evaluator = Evaluator::new(ctx, &point, Some(bits), 0);
    let value = evaluator.value(e)?;
    if value == Evaluation::Undefined {
        return Err(Error::new(
            ErrorKind::Undefined { condition: None },
            "undefined algebraic expression",
        ));
    }
    boxed(&value, bits, ctx.run())
}
fn bounds(ctx: &Ctx<'_>, b: &ComplexBox) -> Result<Area, Error> {
    Ok(Area {
        real_lower: lower(&b.real, ctx.run())?,
        real_upper: upper(&b.real, ctx.run())?,
        imaginary_lower: lower(&b.imaginary, ctx.run())?,
        imaginary_upper: upper(&b.imaginary, ctx.run())?,
    })
}
/// Guaranteed enclosure for selecting a conjugate after elimination.
pub fn area(ctx: &Ctx<'_>, e: Expr, bits: u64) -> Result<Option<Area>, Error> {
    enclosure(ctx, e, bits)?
        .as_ref()
        .map(|b| bounds(ctx, b))
        .transpose()
}

fn possible(ctx: &Ctx<'_>, f: &Poly, z: &ComplexBox, bits: u64) -> Result<bool, Error> {
    let run = ctx.run();
    let mut y = ComplexBox::one();
    for (i, c) in f.coefficients().iter().rev().enumerate() {
        let a = ComplexBox::real(Ball::from_rational(
            &Rational::from_integer(c.clone()),
            bits,
            run,
        )?);
        y = if i == 0 {
            a
        } else {
            y.multiply(z, bits, run)?.add(&a, bits)?
        };
    }
    Ok(y.contains_zero())
}

/// Pick the only possible factor. The caller has a vanishing product.
pub fn select(ctx: &Ctx<'_>, e: Expr, factors: &[(Poly, usize)]) -> Result<usize, Error> {
    for bits in BITS {
        let Some(z) = enclosure(ctx, e, bits)? else {
            continue;
        };
        let mut found = None;
        for (i, (f, _)) in factors.iter().enumerate() {
            if possible(ctx, f, &z, bits)? {
                if found.is_some() {
                    found = None;
                    break;
                }
                found = Some(i);
            }
        }
        if let Some(i) = found {
            return Ok(i);
        }
    }
    Err(Error::new(
        ErrorKind::PrecisionNotReached,
        "could not separate the algebraic factors by enclosure",
    ))
}

/// Remove *all* powers of q. A nonzero complementary factor forces q(e)=0.
fn proves_root(ctx: &Ctx<'_>, e: Expr, ann: &Poly, q: &Poly) -> Result<bool, Error> {
    let run = ctx.run();
    if !quotient::vanishes(ctx, e, ann)? {
        return Ok(false);
    }
    let mut rest = ann.clone();
    while rest.degree() >= q.degree() {
        match rest.divide_exact(q, run) {
            Ok(r) => rest = r,
            Err(cedar_polynomials::PolynomialError::NotDivisible) => break,
            Err(e) => return Err(internal(e)),
        }
    }
    if rest == *ann {
        return Ok(false);
    }
    for bits in BITS {
        let Some(z) = enclosure(ctx, e, bits)? else {
            continue;
        };
        if !possible(ctx, &rest, &z, bits)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Once both values are known roots, count in a common open rectangle.
/// Asymmetric padding avoids imaginary zeros at symmetric corners.
fn same_root(ctx: &Ctx<'_>, q: &Poly, e: Expr, value: Expr) -> Result<bool, Error> {
    for bits in BITS {
        let (Some(a), Some(b)) = (area(ctx, e, bits)?, area(ctx, value, bits)?) else {
            continue;
        };
        if a.real_upper < b.real_lower
            || b.real_upper < a.real_lower
            || a.imaginary_upper < b.imaginary_lower
            || b.imaginary_upper < a.imaginary_lower
        {
            return Ok(false);
        }
        let hull = Area {
            real_lower: a.real_lower.min(b.real_lower),
            real_upper: a.real_upper.max(b.real_upper),
            imaginary_lower: a.imaginary_lower.min(b.imaginary_lower),
            imaginary_upper: a.imaginary_upper.max(b.imaginary_upper),
        };
        let mut rect = widen(&hull, bits, ctx.run())?;
        let pad = widen(&hull, bits - 1, ctx.run())?;
        rect.imaginary_upper = pad.imaginary_upper;
        rect.real_lower = widen(&hull, bits - 2, ctx.run())?.real_lower;
        if q.complex_root_count(&rect, ctx.run()).map_err(internal)? == Some(1) {
            return Ok(true);
        }
    }
    Ok(false)
}

fn canonical_polynomial(ctx: &Ctx<'_>, result: Expr, x: Expr, q: &Poly) -> Result<bool, Error> {
    if !matches!(ctx.view(x)?, NodeView::Symbol(_)) {
        return Ok(false);
    }
    let mut terms = vec![];
    for (i, c) in q.coefficients().iter().enumerate() {
        if c.is_zero() {
            continue;
        }
        let k = ctx.integer(c.clone())?;
        terms.push(if i == 0 {
            k
        } else {
            ctx.multiply(
                k,
                ctx.power(
                    x,
                    ctx.integer(cedar_arithmetic::Integer::from_i64(i as i64))?,
                )?,
            )?
        });
    }
    Ok(result == ctx.construct_builtin(cedar_kernel::BuiltinFunction::Add, &terms)?)
}

// Minimality needs both extracted quotient membership and proved
// irreducibility. Winding counts can refute a witness but are not proof
// of annihilation on this path.
fn minimal(
    ctx: &Ctx<'_>,
    e: Expr,
    q: &Poly,
    irreducible: impl FnOnce() -> Result<bool, Error>,
) -> Result<Level, Error> {
    Ok(
        if super::tower::vanishes(ctx, e, q)?.is_some() && irreducible()? {
            Level::CedarProved
        } else {
            Level::Inconclusive
        },
    )
}
fn equality(ctx: &Ctx<'_>, e: Expr, result: Expr, q: &Poly) -> Result<Level, Error> {
    Ok(if super::tower::same(ctx, e, result, q)? {
        Level::CedarProved
    } else {
        Level::Inconclusive
    })
}

fn replay(ctx: &Ctx<'_>, payload: &[Expr]) -> Result<Option<(irreducible::Replay, Level)>, Error> {
    let &[
        e,
        variable,
        result,
        relation,
        polynomial,
        prime,
        ref lifts @ ..,
    ] = payload
    else {
        return Ok(None);
    };
    let (Some(ann), Some(q)) = (read_lambda(ctx, relation)?, read_lambda(ctx, polynomial)?) else {
        return Ok(None);
    };
    let NodeView::Integer(p) = ctx.view(prime)? else {
        return Ok(None);
    };
    let Some(p) = p.to_i64().and_then(|i| u64::try_from(i).ok()) else {
        return Ok(None);
    };
    let mut parts = vec![];
    for &l in lifts {
        let Some(g) = read_lambda(ctx, l)? else {
            return Ok(None);
        };
        parts.push(g);
    }
    let witness = irreducible::check(ctx, &q, p, &parts)?;
    if witness == irreducible::Replay::Refuted || !proves_root(ctx, e, &ann, &q)? {
        return Ok(None);
    }
    let level = if matches!(ctx.view(variable)?,NodeView::Integer(i) if i.is_zero()) {
        let r = quotient::annihilator(ctx, result)?;
        if !proves_root(ctx, result, &r, &q)? || !same_root(ctx, &q, e, result)? {
            return Ok(None);
        }
        if witness == irreducible::Replay::Proved {
            equality(ctx, e, result, &q)?
        } else {
            Level::Inconclusive
        }
    } else {
        if !canonical_polynomial(ctx, result, variable, &q)? {
            return Ok(None);
        }
        minimal(ctx, e, &q, || Ok(witness == irreducible::Replay::Proved))?
    };
    Ok(Some((witness, level)))
}

pub(crate) fn validated(ctx: &Ctx<'_>, payload: &[Expr]) -> Result<Option<Level>, Error> {
    Ok(replay(ctx, payload)?
        .and_then(|(witness, level)| (witness == irreducible::Replay::Proved).then_some(level)))
}

pub(crate) fn certificate(ctx: &Ctx<'_>, payload: &[Expr]) -> Result<Level, Error> {
    match replay(ctx, payload) {
        Ok(level) => Ok(level.map_or(Level::Failed, |(_, level)| level)),
        Err(e)
            if matches!(
                e.kind,
                ErrorKind::InvalidArgument { .. } | ErrorKind::Undefined { .. }
            ) =>
        {
            Ok(Level::Failed)
        }
        Err(e) => Err(e),
    }
}

pub(crate) fn operation(ctx: &Ctx<'_>, inputs: &[Value], output: &Value) -> Result<Level, Error> {
    let (Some(Value::Expr(e)), Value::Expr(result)) = (inputs.first(), output) else {
        return Ok(Level::Unsupported);
    };
    if let Some(Value::Expr(x)) = inputs.get(1) {
        let Some(q) = read_expanded(ctx, *result, *x)? else {
            return Err(super::refuted(*result, "not a polynomial"));
        };
        if !canonical_polynomial(ctx, *result, *x, &q)?
            || q.leading_coefficient().is_negative()
            || q.content(ctx.run())? != cedar_arithmetic::Integer::ONE
        {
            return Err(super::refuted(*result, "not the normalized polynomial"));
        }
        let ann = quotient::annihilator(ctx, *e)?;
        if !proves_root(ctx, *e, &ann, &q)? {
            return Err(super::refuted(*result, "not an annihilating factor"));
        }
        minimal(ctx, *e, &q, || irreducible::proved_with_search(ctx, &q))
    } else {
        let q = quotient::annihilator(ctx, *result)?;
        let level = equality(ctx, *e, *result, &q)?;
        if level == Level::CedarProved {
            return Ok(level);
        }
        // Failure to obtain a proof does not refute equality. Only
        // disjoint guaranteed enclosures do, without a winding count.
        if let (Some(a), Some(b)) = (area(ctx, *e, 128)?, area(ctx, *result, 128)?)
            && (a.real_upper < b.real_lower
                || b.real_upper < a.real_lower
                || a.imaginary_upper < b.imaginary_lower
                || b.imaginary_upper < a.imaginary_lower)
        {
            return Err(super::refuted(*result, "different algebraic value"));
        }
        Ok(level)
    }
}

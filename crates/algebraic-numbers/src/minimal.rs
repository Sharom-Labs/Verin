//! Explicit algebraic composition. The quotient eliminant can have several
//! factors; only a guaranteed enclosure decides which factor and conjugate.
use crate::{
    cache,
    function::root_function,
    invalid, polynomial_error,
    reading::{expression, lambda_of, polynomial_in},
};
use verin_checking::checkers::roots::{
    minimal::{KIND, area, select},
    quotient::annihilator,
    witness::witness,
};
use verin_kernel::{
    BuiltinFunction, Certificate, Ctx, Error, ErrorKind, Expr, Integer, NodeView, PropertyValue,
    Rational, RuleTheorem, Step, Value,
};
use verin_polynomials::{ComplexBox, IntegerPolynomial as Poly, RootLocation};

pub(crate) fn polynomial(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let x = expression(args, 1, "variable")?;
    if !matches!(ctx.view(x)?, NodeView::Symbol(_)) {
        return Err(invalid(
            "variable",
            "the polynomial variable must be a symbol",
        ));
    }
    let receiver = expression(args, 0, "expression")?;
    if ctx.facts(receiver)?.domain.shape.is_some() {
        let value = ctx.force(receiver)?;
        let bare = match ctx.view(value)? {
            NodeView::Guarded { value, .. } => value,
            _ => value,
        };
        if let NodeView::Call { function, .. } = ctx.view(bare)?
            && let Some(key) = ctx.registry().property_key(crate::MINIMAL_POLYNOMIAL_HOOK)
            && let Some(PropertyValue::Native(compute)) = ctx.registry().property(function, key)
        {
            return compute(ctx, &[Value::Expr(value), Value::Expr(x)]);
        }
        return Err(invalid(
            "expression",
            "minimal_polynomial needs an algebraic scalar or an explicit rational matrix",
        ));
    }
    compose(ctx, args, Some(x))
}
pub(crate) fn to_root(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    compose(ctx, args, None)
}

fn compose(ctx: &Ctx<'_>, args: &[Value], variable: Option<Expr>) -> Result<Value, Error> {
    let e = expression(args, 0, "expression")?;
    let ann = annihilator(ctx, e)?;
    let factors = ann.factor(ctx.run()).map_err(polynomial_error)?.factors;
    let q = &factors[select(ctx, e, &factors)?].0;
    let result = if let Some(x) = variable {
        polynomial_in(ctx, q, x)?
    } else {
        let index = conjugate(ctx, e, q)?;
        cache::remember_irreducible(q);
        ctx.construct(
            root_function(ctx)?,
            &[
                lambda_of(ctx, q)?,
                ctx.integer(Integer::from_i64(index as i64))?,
            ],
        )?
    };
    let name = if variable.is_some() {
        "minimal_polynomial"
    } else {
        "to_root"
    };
    if ctx.recording()
        && let (Some(operation), Some(kind)) =
            (ctx.operation(name), ctx.registry().certificate_kind(KIND))
    {
        let (p, lifts) = witness(ctx, q)?;
        let mut payload = vec![
            e,
            variable.unwrap_or(ctx.integer(Integer::ZERO)?),
            result,
            lambda_of(ctx, &ann)?,
            lambda_of(ctx, q)?,
            ctx.integer(Integer::from_u64(p))?,
        ];
        for g in lifts {
            payload.push(lambda_of(ctx, &g)?);
        }
        let claim = ctx.claim_call(BuiltinFunction::Tuple, &payload)?;
        let mut cites = vec![RuleTheorem(
            "Verin.Rules.minimalPolynomialCertificate".into(),
        )];
        if variable.is_none() {
            cites.push(RuleTheorem("Verin.Rules.toRootCertificate".into()));
        }
        ctx.record(|| Step {
            operation,
            inputs: args.to_vec(),
            output: Value::Expr(result),
            rule: None,
            certificate: Some(Certificate {
                kind,
                claim,
                payload,
                cites,
            }),
        });
    }
    Ok(Value::Expr(result))
}

fn overlaps(a: &ComplexBox, location: &RootLocation) -> bool {
    match location {
        RootLocation::Real(r) => {
            a.imaginary_lower <= Rational::ZERO
                && a.imaginary_upper >= Rational::ZERO
                && a.real_lower <= r.upper
                && a.real_upper >= r.lower
        }
        RootLocation::Complex(b) => {
            a.real_lower <= b.real_upper
                && b.real_lower <= a.real_upper
                && a.imaginary_lower <= b.imaginary_upper
                && b.imaginary_lower <= a.imaginary_upper
        }
    }
}

fn conjugate(ctx: &Ctx<'_>, e: Expr, q: &Poly) -> Result<usize, Error> {
    if q.degree() == Some(1) {
        return Ok(0);
    }
    if cache::use_index_cache(q)
        && area(ctx, e, 48)?
            .is_some_and(|z| z.imaginary_lower.is_zero() && z.imaginary_upper.is_zero())
    {
        let intervals = cache::with_real(ctx, q, |real| real.to_vec())?;
        let mut roots: Vec<_> = intervals.into_iter().enumerate().collect();
        for bits in [48, 96, 192, 384, 768, 1536, 3072, 6144] {
            let Some(b) = area(ctx, e, bits)? else {
                continue;
            };
            roots.retain(|(_, r)| b.real_lower <= r.upper && r.lower <= b.real_upper);
            if let [(index, _)] = roots.as_slice() {
                return Ok(*index);
            }
            for (_, r) in &mut roots {
                *r = q
                    .refine_real_root(r, bits, ctx.run())
                    .map_err(polynomial_error)?;
            }
        }
        return Err(Error::new(
            ErrorKind::PrecisionNotReached,
            "could not separate the real conjugates of the algebraic number",
        ));
    }
    let isolation = cache::isolation(ctx, q)?;
    let mut roots: Vec<_> = (0..isolation.len())
        .filter_map(|i| isolation.location(i).map(|r| (i, r)))
        .collect();
    for bits in [48, 96, 192, 384, 768, 1536, 3072, 6144] {
        let Some(b) = area(ctx, e, bits)? else {
            continue;
        };
        roots.retain(|(_, r)| overlaps(&b, r));
        if let [(i, _)] = roots.as_slice() {
            return Ok(*i);
        }
        for (_, r) in &mut roots {
            *r = match r {
                RootLocation::Real(a) => RootLocation::Real(
                    q.refine_real_root(a, bits, ctx.run())
                        .map_err(polynomial_error)?,
                ),
                RootLocation::Complex(a) => RootLocation::Complex(
                    q.refine_complex_root(a, bits, ctx.run())
                        .map_err(polynomial_error)?,
                ),
            };
        }
    }
    Err(Error::new(
        ErrorKind::PrecisionNotReached,
        "could not separate the conjugates of the algebraic number",
    ))
}

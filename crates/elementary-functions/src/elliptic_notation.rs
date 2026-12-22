//! Translate the amplitude and the parameter/modulus choice to a canonical call.

use verin_kernel::{
    Construction, Ctx, Error, ErrorKind, Integer, NodeView, RuleOutcome, StandardDomain, Value,
};

fn invalid(parameter: &'static str, message: &'static str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: parameter.into(),
        },
        message,
    )
}

pub(super) fn operation(ctx: &Ctx<'_>, name: &str, args: &[Value]) -> Result<Value, Error> {
    let (phi, characteristic, parameter, modulus) = match args {
        [phi, parameter, modulus] => (phi, None, parameter, modulus),
        [phi, n @ Value::Expr(_), parameter, modulus] => (phi, Some(n), parameter, modulus),
        _ => {
            return Err(invalid(
                "arguments",
                "expected amplitude and elliptic parameters",
            ));
        }
    };
    let m = match (parameter, modulus) {
        (Value::Expr(m), Value::Nothing) => *m,
        (Value::Nothing, Value::Expr(k)) => ctx.power(*k, ctx.integer(Integer::from_i64(2))?)?,
        _ => {
            return Err(invalid(
                "parameter",
                "pass exactly one of parameter=m or modulus=k",
            ));
        }
    };
    let mut operands = Vec::with_capacity(3);
    match phi {
        Value::Nothing => (),
        Value::Expr(_) => operands.push(phi.clone()),
        _ => return Err(invalid("phi", "the amplitude must be a scalar expression")),
    }
    if let Some(n) = characteristic {
        operands.push(n.clone());
    }
    operands.push(Value::Expr(m));
    crate::construct_notation(ctx, name, operands.len(), &operands)
}

pub(super) fn construct(c: &mut Construction<'_, '_>, second: bool) -> Result<RuleOutcome, Error> {
    check_arity(c, 1)?;
    let ctx = c.ctx();
    let (phi, m) = match *c.arguments() {
        [m] => (None, m),
        [phi, m] => (Some(phi), m),
        _ => unreachable!("validated elliptic arity"),
    };
    match ctx.view(m)? {
        NodeView::Integer(n) if n.is_zero() => {
            if let Some(phi) = phi {
                if ctx
                    .facts(phi)?
                    .domain
                    .standard
                    .contains(StandardDomain::REALS)
                {
                    return Ok(RuleOutcome::Replace(phi));
                }
            } else {
                let id = ctx.registry().function("pi").expect("registered pi");
                let half = ctx.power(
                    ctx.integer(Integer::from_i64(2))?,
                    ctx.integer(Integer::from_i64(-1))?,
                )?;
                return Ok(RuleOutcome::Replace(
                    ctx.multiply(ctx.construct(id, &[])?, half)?,
                ));
            }
        }
        NodeView::Integer(n) if second && phi.is_none() && *n == Integer::ONE => {
            return Ok(RuleOutcome::Replace(ctx.integer(Integer::ONE)?));
        }
        _ => {}
    }
    Ok(RuleOutcome::Keep)
}

pub(super) fn construct_third(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    check_arity(c, 2)?;
    let ctx = c.ctx();
    let [amplitude @ .., n, m] = c.arguments() else {
        unreachable!("validated third-kind elliptic arity");
    };
    if matches!(ctx.view(*n)?, NodeView::Integer(n) if n.is_zero()) {
        let first = ctx
            .registry()
            .function("elliptic_integral_first_kind")
            .expect("registered complete and incomplete first kind");
        let mut args = amplitude.to_vec();
        args.push(*m);
        return Ok(RuleOutcome::Replace(ctx.construct(first, &args)?));
    }
    Ok(RuleOutcome::Keep)
}

pub(super) fn construct_jacobi(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    if c.arguments().len() == 2 {
        Ok(RuleOutcome::Keep)
    } else {
        Err(invalid(
            "arguments",
            "expected the argument and one elliptic parameter",
        ))
    }
}

fn check_arity(c: &Construction<'_, '_>, complete: usize) -> Result<(), Error> {
    if matches!(c.arguments().len(), n if n == complete || n == complete + 1) {
        Ok(())
    } else {
        Err(invalid(
            "arguments",
            "expected elliptic parameters and optional amplitude",
        ))
    }
}

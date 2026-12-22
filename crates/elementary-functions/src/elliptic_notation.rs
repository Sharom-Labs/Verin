//! Translate the amplitude and the parameter/modulus choice to a canonical call.

use verin_kernel::{Construction, Ctx, Error, ErrorKind, Integer, RuleOutcome, Value};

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

pub(super) fn construct(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    check_arity(c, 1)
}

pub(super) fn construct_third(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    check_arity(c, 2)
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

fn check_arity(c: &Construction<'_, '_>, complete: usize) -> Result<RuleOutcome, Error> {
    if matches!(c.arguments().len(), n if n == complete || n == complete + 1) {
        Ok(RuleOutcome::Keep)
    } else {
        Err(invalid(
            "arguments",
            "expected elliptic parameters and optional amplitude",
        ))
    }
}

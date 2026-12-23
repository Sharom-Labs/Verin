//! Branch selection and exact values of the inverse of `w * exp(w)`.

use verin_kernel::{
    BuiltinFunction as F, Construction, Ctx, Error, ErrorKind, Expr, FactBits, Facts, Integer,
    NodeView, RegistrationError, RegistryBuilder, RuleOutcome, StandardDomain,
};

const NAME: &str = "lambert_w";

pub(super) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    let mut descriptor = super::descriptor(NAME, 2, Some(construct), Some(facts));
    // In math text the omitted branch has the same default as in Python.
    descriptor.arity = None;
    let id = builder.function(descriptor)?;
    let enclosure = builder.property_key(super::ENCLOSURE);
    builder.function_property(
        id,
        enclosure,
        verin_kernel::PropertyValue::Native(super::enclosure::lambert_w),
    )?;
    Ok(())
}

/// On positive exact reals the principal `w` is the unique real inverse
/// of `w·exp(w)` on the positive half-line, and is itself positive.
fn facts(ctx: &Ctx<'_>, _: verin_kernel::FunctionId, arguments: &[Expr]) -> Facts {
    let [z, k] = arguments else {
        return Facts::default();
    };
    if matches!(ctx.view(*k), Ok(NodeView::Integer(n)) if n.is_zero())
        && crate::facts::number(ctx, *z).is_ok_and(|z| z.is_some_and(|q| q.signum() > 0))
    {
        return crate::facts::with_bits(
            StandardDomain::REALS,
            FactBits::POSITIVE | FactBits::NONNEGATIVE | FactBits::NONZERO,
        );
    }
    Facts::default()
}

fn integer(ctx: &Ctx<'_>, n: i64) -> Result<Expr, Error> {
    ctx.integer(Integer::from_i64(n))
}

fn invalid(parameter: &str, message: &str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: parameter.into(),
        },
        message,
    )
}

fn construct(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let (&z, &k) = match c.arguments() {
        [z] => return Ok(RuleOutcome::Rebuild(vec![*z, integer(ctx, 0)?])),
        [z, k] => (z, k),
        _ => return Err(invalid("branch", "use lambert_w(z, branch=0)")),
    };
    let branch = match ctx.view(k)? {
        NodeView::Integer(n) => Some(n),
        NodeView::Symbol(id)
            if ctx.symbol_definition(id)?.domain.is_some_and(|d| {
                matches!(ctx.view(d), Ok(NodeView::Call { function, arguments: [] })
                if ctx.registry().function("Integers") == Some(function))
            }) =>
        {
            None
        }
        _ => {
            return Err(invalid(
                "branch",
                "use an integer or a symbol declared in Integers",
            ));
        }
    };
    let minus_one = Integer::from_i64(-1);
    if ctx.facts(z)?.bits.contains(FactBits::ZERO) {
        return match branch {
            Some(n) if n.is_zero() => Ok(RuleOutcome::Replace(integer(ctx, 0)?)),
            Some(_) => Err(super::guards::undefined(
                None,
                "only the principal branch is defined at zero",
            )),
            None => {
                let zero = integer(ctx, 0)?;
                c.require(ctx.construct_builtin(F::Equal, &[k, zero])?);
                Ok(RuleOutcome::Replace(zero))
            }
        };
    }
    if branch.is_some_and(|n| n.is_zero() || *n == minus_one) {
        let e = super::constants::euler(ctx)?;
        let neg = integer(ctx, -1)?;
        if z == ctx.multiply(neg, ctx.power(e, neg)?)? {
            return Ok(RuleOutcome::Replace(neg));
        }
        if z == e && branch.is_some_and(Integer::is_zero) {
            return Ok(RuleOutcome::Replace(integer(ctx, 1)?));
        }
    }
    Ok(RuleOutcome::Keep)
}

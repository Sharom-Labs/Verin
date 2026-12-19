//! Kronecker's delta is an equality indicator, not a Dirac delta. Exact
//! rational leaves need no simplify pass; symbolic equality is left alone.

use verin_kernel::{
    Construction, Ctx, Decorations, Error, FactBits, Facts, FunctionDescriptor, FunctionId,
    FunctionProperties, Integer, NodeView, PropertyValue, Rational, RegistrationError,
    RegistryBuilder, RuleOutcome, StandardDomain,
};

pub(super) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    let function = builder.function(FunctionDescriptor {
        name: "kronecker_delta".into(),
        decorations: Decorations::default(),
        arity: Some(2),
        properties: FunctionProperties::default(),
        construct: Some(construct),
        facts: Some(facts),
    })?;
    let key = builder.property_key(super::TOTAL);
    builder.function_property(function, key, PropertyValue::Flag(true))
}

fn construct(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let &[a, b] = construction.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    let rational = |e| -> Result<Option<Rational>, Error> {
        Ok(match ctx.view(e)? {
            NodeView::Integer(n) => Some(Rational::from_integer(n.clone())),
            NodeView::Rational(q) => Some(q.clone()),
            _ => None,
        })
    };
    let (Some(a), Some(b)) = (rational(a)?, rational(b)?) else {
        return Ok(RuleOutcome::Keep);
    };
    construction.cite("Verin.Rules.kroneckerEvaluate");
    Ok(RuleOutcome::Replace(ctx.integer(if a == b {
        Integer::ONE
    } else {
        Integer::ZERO
    })?))
}

fn facts(ctx: &Ctx<'_>, _: FunctionId, arguments: &[verin_kernel::Expr]) -> Facts {
    if !arguments
        .iter()
        .all(|&e| ctx.facts(e).is_ok_and(|f| f.is_finite_scalar()))
    {
        return Facts::default();
    }
    let mut facts = Facts::default();
    facts.domain.standard = StandardDomain(
        StandardDomain::NATURALS
            | StandardDomain::INTEGERS
            | StandardDomain::RATIONALS
            | StandardDomain::REALS
            | StandardDomain::COMPLEXES,
    );
    facts.bits = FactBits(FactBits::SCALAR | FactBits::NONNEGATIVE);
    facts
}

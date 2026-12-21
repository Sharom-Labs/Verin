//! The `root` function: construction (canonical form) and registration.

use verin_kernel::{
    Construction, Ctx, Decorations, Error, ErrorKind, Expr, FunctionDescriptor, FunctionId,
    FunctionProperties, Integer, NodeView, PropertyValue, RegistrationError, RegistryBuilder,
    RuleOutcome,
};
use verin_polynomials::{IntegerPolynomial, RootLocation};

use crate::reading::{integer_form, lambda_of, lambda_polynomial};
use crate::{CONSTANT_ENCLOSURE, cache, invalid, order, polynomial_error, radicals};

/// The function's exact name.
pub const ROOT: &str = "root";

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    let id = builder.function(FunctionDescriptor {
        name: ROOT.into(),
        decorations: Decorations::default(),
        arity: Some(2),
        properties: FunctionProperties::default(),
        construct: Some(construct),
        facts: Some(crate::facts::facts),
    })?;
    let key = builder.property_key(CONSTANT_ENCLOSURE);
    builder.function_property(id, key, PropertyValue::Native(crate::enclosure::enclosure))?;
    Ok(())
}

/// The registered `root` function.
pub(crate) fn root_function(ctx: &Ctx<'_>) -> Result<FunctionId, Error> {
    ctx.registry()
        .function(ROOT)
        .ok_or_else(|| Error::new(ErrorKind::Internal, "the root function is not registered"))
}

/// A canonical root node's polynomial and location.
pub(crate) struct RootParts {
    pub(crate) polynomial: IntegerPolynomial,
    pub(crate) location: Option<RootLocation>,
}

/// The parts of a kept (canonical) root node's arguments.
pub(crate) fn root_parts(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<RootParts, Error> {
    let (polynomial, index) = read_arguments(ctx, arguments)?;
    let real = if cache::use_index_cache(&polynomial) {
        cache::with_real(ctx, &polynomial, |roots| roots.get(index).cloned())?
    } else {
        None
    };
    let location = if let Some(interval) = real {
        Some(RootLocation::Real(interval))
    } else {
        cache::isolation(ctx, &polynomial)?.location(index)
    };
    Ok(RootParts {
        polynomial,
        location,
    })
}

pub(crate) fn read_arguments(
    ctx: &Ctx<'_>,
    arguments: &[Expr],
) -> Result<(IntegerPolynomial, usize), Error> {
    let [lambda, index] = arguments else {
        return Err(invalid("root", "root takes a polynomial and an index"));
    };
    let Some(coefficients) = lambda_polynomial(ctx, *lambda)? else {
        return Err(invalid(
            "polynomial",
            "the first argument of root must be a polynomial function (t ↦ p(t)) with rational coefficients",
        ));
    };
    let polynomial = integer_form(ctx, &coefficients)?;
    let degree = polynomial.degree().unwrap_or(0);
    let index = match ctx.view(*index)? {
        NodeView::Integer(value) => value.to_i64(),
        _ => None,
    };
    match index {
        Some(index) if index >= 0 && (index as usize) < degree => Ok((polynomial, index as usize)),
        _ => Err(invalid(
            "index",
            format!(
                "the index of a root of a polynomial of degree {degree} must be an integer from 0 to {}",
                degree.saturating_sub(1)
            ),
        )),
    }
}

fn construct(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let arguments = construction.arguments();
    let (polynomial, index) = read_arguments(ctx, arguments)?;
    if !cache::is_known_irreducible(&polynomial) {
        let factorization = polynomial.factor(ctx.run()).map_err(polynomial_error)?;
        let irreducible = factorization.factors.len() == 1
            && factorization.factors[0].1 == 1
            && factorization.factors[0].0 == polynomial;
        if !irreducible {
            let ordered = order::ordered_roots(ctx, &factorization.factors)?;
            let chosen = &ordered.roots[index];
            let factor = &factorization.factors[chosen.factor].0;
            cache::remember_irreducible(factor);
            return Ok(RuleOutcome::Rebuild(vec![
                lambda_of(ctx, factor)?,
                ctx.integer(Integer::from_i64(chosen.index as i64))?,
            ]));
        }
        cache::remember_irreducible(&polynomial);
    }
    if let Some(value) = radicals::fold(ctx, &polynomial, index)? {
        return Ok(RuleOutcome::Replace(value));
    }
    let canonical = lambda_of(ctx, &polynomial)?;
    if canonical != arguments[0] {
        return Ok(RuleOutcome::Rebuild(vec![canonical, arguments[1]]));
    }
    Ok(RuleOutcome::Keep)
}

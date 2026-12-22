//! The affine point domain and real unit vectors. Their members have
//! rank one; only a unit-vector domain promises unit length.

use verin_kernel::{
    Construction, Ctx, Error, ErrorKind, Expr, Facts, NodeView, NotationMetadata,
    RegistrationError, RegistryBuilder, RuleOutcome, Shape, StandardDomain, StaticNotation as N,
    StaticNotations, Value,
};

const EUCLIDEAN: &str = "EuclideanSpace";
const UNIT_VECTORS: &str = "UnitVectors";

pub(super) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    static HEADS: [N; 2] = [
        N::head(EUCLIDEAN, 1).with_metadata(domain),
        N::head(UNIT_VECTORS, 1).with_metadata(domain),
    ];
    builder.static_notations(StaticNotations::new(&HEADS))
}

pub(super) fn register_operations(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    static OPERATIONS: [N; 2] = [
        N::operation(
            "euclidean_space",
            |ctx, args| construct(ctx, EUCLIDEAN, args),
            0,
        ),
        N::operation(
            "unit_vectors",
            |ctx, args| construct(ctx, UNIT_VECTORS, args),
            0,
        ),
    ];
    builder.static_notations(StaticNotations::new(&OPERATIONS))
}

fn domain(_: &str) -> NotationMetadata {
    NotationMetadata {
        construct: Some(validate),
        facts: None,
        properties: &[],
    }
}

fn construct(ctx: &Ctx<'_>, name: &str, args: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(n)] = args else {
        return Err(dimension_error());
    };
    let head = ctx
        .registry()
        .function(name)
        .ok_or_else(|| Error::new(ErrorKind::Internal, "geometric domain is not registered"))?;
    Ok(Value::Expr(ctx.construct(head, &[*n])?))
}

fn validate(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let [n] = c.arguments() else {
        return Err(dimension_error());
    };
    if !is_natural(c.ctx(), *n)? {
        return Err(dimension_error());
    }
    Ok(RuleOutcome::Keep)
}

pub(super) fn is_natural(ctx: &Ctx<'_>, n: Expr) -> Result<bool, Error> {
    Ok(
        matches!(ctx.view(n)?, NodeView::Integer(value) if !value.is_negative())
            || ctx
                .facts(n)?
                .domain
                .standard
                .contains(StandardDomain::NATURALS),
    )
}

pub(super) fn members(ctx: &Ctx<'_>, name: &str, args: &[Expr]) -> Result<Option<Facts>, Error> {
    if !matches!(name, EUCLIDEAN | UNIT_VECTORS) {
        return Ok(None);
    }
    let [n] = args else {
        return Err(dimension_error());
    };
    let mut f = Facts::default();
    f.domain.shape = Some(Shape(vec![*n]));
    f.domain.standard = StandardDomain(StandardDomain::REALS | StandardDomain::COMPLEXES);
    // Verify the dimension even when constructing a symbol from a deserialized domain.
    if !is_natural(ctx, *n)? {
        return Err(dimension_error());
    }
    Ok(Some(f))
}

fn dimension_error() -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "dimension".into(),
        },
        "give a nonnegative integer dimension",
    )
}

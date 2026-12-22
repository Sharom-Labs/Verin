//! The domain-facts hook: what every member of a declared symbol domain
//! provably is. Only claims that hold for every member are made.

use verin_kernel::{Ctx, Error, ErrorKind, Expr, Facts, NodeView, PropertyValue};

use crate::{functions, geometry, interval, standard};

/// The property (a `Formula`) by which a crate that registers its own set
/// function gives the facts of its members: the formula returns a set
/// every member of whose facts each member of the plug-in's set also has.
pub const MEMBER_FACTS_FROM: &str = "member_facts_from";

pub(crate) fn facts(ctx: &Ctx<'_>, set: Expr) -> Result<Facts, Error> {
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(set)?
        && let Some(descriptor) = ctx.registry().function_descriptor(function)
        && descriptor.decorations.is_empty()
    {
        if function == verin_kernel::BuiltinFunction::Power.id()
            && let [base, shape] = arguments
        {
            let dims = match ctx.view(*shape)? {
                NodeView::Call {
                    function,
                    arguments,
                } if function == verin_kernel::BuiltinFunction::Tuple.id()
                    && arguments.len() == 2 =>
                {
                    arguments.to_vec()
                }
                _ => vec![*shape],
            };
            let entry = facts(ctx, *base)?;
            if !entry.is_finite_scalar() {
                return Err(Error::new(
                    ErrorKind::InvalidArgument {
                        parameter: "domain".into(),
                    },
                    "use a scalar entry domain such as Reals",
                ));
            }
            for &d in &dims {
                if !geometry::is_natural(ctx, d)? {
                    return Err(Error::new(
                        ErrorKind::ShapeMismatch,
                        "dimensions must be nonnegative integers",
                    ));
                }
            }
            let mut result = Facts::default();
            result.domain.standard = entry.domain.standard;
            result.domain.shape = Some(verin_kernel::Shape(dims));
            return Ok(result);
        }
        if let Some(facts) = geometry::members(ctx, &descriptor.name, arguments)? {
            return Ok(facts);
        }
        if descriptor.name == interval::NAME {
            return interval::member_facts(ctx, arguments);
        }
        if descriptor.name == functions::NAME {
            return Ok(functions::member_facts());
        }
        if arguments.is_empty()
            && let Some(facts) = standard::member_facts(&descriptor.name)
        {
            return Ok(facts);
        }
        // A set another crate owns (a plug-in's `Quantities(kind, values)`)
        // names a set whose members' facts its own members share.
        if let Some(key) = ctx.registry().property_key(MEMBER_FACTS_FROM)
            && let Some(PropertyValue::Formula(hook)) = ctx.property(function, key)
        {
            let proxy = hook(ctx, arguments)?;
            if proxy != set {
                return facts(ctx, proxy);
            }
        }
    }
    Err(Error::new(
        ErrorKind::InvalidArgument {
            parameter: "domain".into(),
        },
        "a domain must be a set, such as Reals, Interval(0, 1, false, false), or Functions(Reals, 1)",
    ))
}

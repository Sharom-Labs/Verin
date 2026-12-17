//! The domain-facts hook: what every member of a declared symbol domain
//! provably is. Only claims that hold for every member are made.

use cedar_kernel::{Ctx, Error, ErrorKind, Expr, Facts, NodeView};

use crate::{functions, interval, standard};

pub(crate) fn facts(ctx: &Ctx<'_>, set: Expr) -> Result<Facts, Error> {
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(set)?
        && let Some(descriptor) = ctx.registry().function_descriptor(function)
        && descriptor.decorations.is_empty()
    {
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
    }
    Err(Error::new(
        ErrorKind::InvalidArgument {
            parameter: "domain".into(),
        },
        "a domain must be a set, such as Reals, Interval(0, 1, false, false), or Functions(Reals, 1)",
    ))
}

//! Numerical clients ask for terms or proved contracting tails; the
//! symbolic method is not called, even if the invocation has been memoized.

use verin_kernel::{
    Ctx, Error, FactSlotDescriptor, FactValue, Facts, NodeView, Rational, RegistrationError,
    RegistryBuilder, Value,
};

use super::{
    SUM, admissible, binder, domain::Domain, expression, geometric, input, int, powers, scoped,
    specialize, tuple, visit_finite,
};
use verin_kernel::Expr;

#[doc(hidden)]
pub use powers::InversePower;

const INPUT_SLOTS: [&str; 3] = [
    "sum.numeric_source",
    "sum.numeric_variables",
    "sum.numeric_domain",
];

pub(super) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    for name in INPUT_SLOTS {
        builder.fact_slot(FactSlotDescriptor {
            name: name.into(),
            hook: |_, _| Ok(None),
        })?;
    }
    Ok(())
}

pub(super) fn validate(ctx: &Ctx<'_>, _: &str, args: &[Value]) -> Result<Facts, Error> {
    let parsed = input(ctx, args)?;
    if !matches!(ctx.view(parsed.over)?, NodeView::Pending(_)) {
        Domain::read(ctx, parsed.over, parsed.variables.len())?;
    }
    Ok(Facts::default())
}

pub(super) fn facts(ctx: &Ctx<'_>, name: &str, args: &[Value]) -> Result<Facts, Error> {
    let mut facts = validate(ctx, name, args)?;
    let [source, indices, over] = args else {
        unreachable!("validated input")
    };
    for ((value, parameter), key) in [
        (source, "expression"),
        (indices, "variables"),
        (over, "over"),
    ]
    .into_iter()
    .zip(INPUT_SLOTS)
    {
        let slot = ctx.fact_slot(key).expect("registered with sum");
        facts.slots.push((
            slot,
            FactValue(expression(ctx, value, parameter)?.to_bits()),
        ));
    }
    Ok(facts)
}

/// Recover the scoped source of a pending sum without invoking its solver.
#[doc(hidden)]
pub fn pending_sum(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Expr>, Error> {
    if !matches!(ctx.view(e)?, NodeView::Pending(_)) {
        return Ok(None);
    }
    let facts = ctx.facts(e)?;
    let slot = |name| {
        let key = ctx.fact_slot(name)?;
        facts
            .slots
            .iter()
            .find_map(|(id, v)| (key == *id).then_some(Expr::from_bits(v.0)))
    };
    let [Some(body), Some(indices), Some(over)] = INPUT_SLOTS.map(slot) else {
        return Ok(None);
    };
    let args = [
        Value::Expr(ctx.force_tree(body)?),
        Value::Expr(indices),
        Value::Expr(ctx.force_tree(over)?),
    ];
    let call = input(ctx, &args)?;
    let body = binder::abstract_body(ctx, call.source, &call.variables)?;
    let source = scoped(ctx, body, call.over, &call.domains, SUM)?;
    binder::with_names(ctx, source, &call.variables).map(Some)
}

/// Internal bridge to the numerical evaluator. Outer `None` is not a sum;
/// `Unsupported` is a sum for which no enclosure is justified.
#[doc(hidden)]
pub enum NumericSum {
    Unsupported,
    Finite(Vec<Expr>),
    Geometric(Vec<(Rational, Rational)>),
    InversePowers(Vec<powers::InversePower>),
}

#[doc(hidden)]
pub fn numeric_sum(ctx: &Ctx<'_>, e: Expr) -> Result<Option<NumericSum>, Error> {
    let e = binder::names(ctx, e)?.map_or(e, |(value, _)| value);
    let (body, over, domains) = match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments: [body, over, extra @ ..],
        } if ctx.registry().function(SUM) == Some(function) => {
            let NodeView::Lambda { arity, .. } = ctx.view(*body)? else {
                return Ok(Some(NumericSum::Unsupported));
            };
            let domains = if let [encoded] = extra {
                let Some(items) = tuple(ctx, *encoded)? else {
                    return Ok(Some(NumericSum::Unsupported));
                };
                if items.len() != arity as usize {
                    return Ok(Some(NumericSum::Unsupported));
                }
                items
                    .iter()
                    .map(|&item| {
                        Ok(if tuple(ctx, item)? == Some(&[]) {
                            None
                        } else {
                            Some(item)
                        })
                    })
                    .collect::<Result<_, Error>>()?
            } else {
                vec![None; arity as usize]
            };
            (*body, *over, domains)
        }
        _ => return Ok(None),
    };
    let domain = Domain::read(ctx, over, domains.len())?;
    let mut terms = Vec::new();
    if visit_finite(ctx, domains.len(), domain, &mut |point| {
        terms.push(specialize(ctx, body, &domains, point)?);
        Ok(true)
    })? {
        return Ok(Some(NumericSum::Finite(terms)));
    }
    if domains.len() != 1 || !admissible(ctx, domains[0], domain)? {
        return Ok(Some(NumericSum::Unsupported));
    }
    if let Domain::Right(start) | Domain::Left(start) = domain
        && let Some(terms) = powers::read(ctx, body, start, matches!(domain, Domain::Left(_)))?
        && terms.iter().all(|p| p.exponent > 1)
    {
        return Ok(Some(NumericSum::InversePowers(terms)));
    }
    let tails = match domain {
        Domain::Right(a) => geometric::tail(ctx, body, a, false)?,
        Domain::Left(b) => geometric::tail(ctx, body, b, true)?,
        Domain::Both => match (
            geometric::tail(ctx, body, int(ctx, 0)?, false)?,
            geometric::tail(ctx, body, int(ctx, -1)?, true)?,
        ) {
            (Some(mut right), Some(left)) => {
                right.extend(left);
                Some(right)
            }
            _ => None,
        },
        _ => None,
    };
    Ok(Some(
        tails.map_or(NumericSum::Unsupported, NumericSum::Geometric),
    ))
}

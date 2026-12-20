//! The `rewrite_chain` certificate kind: the steps a result was built by,
//! optionally citing local Lean theorems or recognized external rules.
//!
//! Payload layout (format version 2), one expression per step:
//! `tuple(function, tuple(arguments...), output, tuple(conditions...),
//! tuple(theorem indices...))`, where `function` is the function as a
//! value, the indices point into the certificate's `cites` (sorted, without
//! duplicates), and the step's input `function(arguments)` is never built:
//! it need not be canonical. Facts a step assumed (inside `.assume`) are
//! written as conditions (`x ∈ Reals`, `x ≥ 0`). Output guards stay on the
//! output; the condition tuple contains only premises.
//! An identity (from `simplify`) starts with `tuple(input, result, input guards, result guards)`,
//! so any guards on either side survive equation construction.

mod assumed;
mod claims;

pub(crate) use assumed::step_conditions;

use verin_arithmetic::Integer;
use verin_kernel::{
    BuiltinFunction, Certificate, CertificateKindDescriptor, ConstructionStep, Ctx, Error,
    ErrorKind, Expr, NodeView, RegistrationError, RegistryBuilder, RuleTheorem,
};

pub use claims::claim;

/// The kind's exact name, as the declarations spell it.
pub const REWRITE_CHAIN: &str = "rewrite_chain";
/// The version of the payload layout above.
pub const REWRITE_CHAIN_VERSION: u32 = 2;

/// An identity: payload `[input, result]` (format version 1).
pub const EXPANSION: &str = "expansion";
/// Cancellation as an identity with equal domains: `[input, result]` (version 1).
pub const CANCELLATION: &str = "cancellation";
/// A product that multiplies back: payload `[input, product]` (version 1).
pub const FACTORIZATION: &str = "factorization";
/// A gcd and its cofactors: payload `[a, b, g, a / g, b / g]`, optionally
/// followed by Bézout coefficients `[s, t]` with `s*a + t*b = g` (version 1).
pub const GCD_COFACTORS: &str = "gcd_cofactors";
/// A pseudo-division: payload `[a, b, variable, remainder, quotient]` with
/// `lc(b)^(m - n + 1) a = quotient b + remainder` (version 1).
pub const PSEUDO_DIVISION: &str = "pseudo_division";
/// A resultant: payload `[a, b, variable, resultant]` (version 1).
pub const RESULTANT: &str = "resultant";
/// A discriminant: payload `[f, variable, discriminant]` (version 1).
pub const DISCRIMINANT: &str = "discriminant";
/// A subresultant sequence: payload `[a, b, variable, elements...]`
/// (version 1).
pub const SUBRESULTANT_SEQUENCE: &str = "subresultant_sequence";
/// A total degree: payload `[expression, tuple(variables...), degree]`
/// (version 1).
pub const DEGREE: &str = "degree";

/// Lifted definitions (`lift_repeated`): payload `[input, reduced, s1, v1,
/// s2, v2, ...]`; substituting the definitions into `reduced`, last first,
/// gives `input` exactly (version 1).
pub const LIFTED_DEFINITIONS: &str = "lifted_definitions";

/// Registers `rewrite_chain`, then every kind a checker module reads (each
/// module lists its own; see `checkers::ALL`).
pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.certificate_kind(CertificateKindDescriptor {
        name: REWRITE_CHAIN.into(),
        format_version: REWRITE_CHAIN_VERSION,
    })?;
    for name in crate::checkers::certificate_kinds() {
        builder.certificate_kind(CertificateKindDescriptor {
            name: name.into(),
            format_version: if name == crate::checkers::roots::ROOT_ISOLATION {
                2
            } else {
                1
            },
        })?;
    }
    Ok(())
}

fn malformed(what: &str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "certificate".into(),
        },
        format!("this is not a valid rewrite_chain certificate: {what}"),
    )
}

/// Builds a `rewrite_chain` certificate for `claim` from construction steps.
pub fn rewrite_chain(
    ctx: &Ctx<'_>,
    claim: Expr,
    steps: &[ConstructionStep],
) -> Result<Certificate, Error> {
    let kind = ctx
        .registry()
        .certificate_kind(REWRITE_CHAIN)
        .ok_or_else(|| Error::new(ErrorKind::Internal, "rewrite_chain is not registered"))?;
    let mut cites: Vec<RuleTheorem> = steps
        .iter()
        .flat_map(|step| step.theorems.iter().cloned())
        .collect();
    cites.sort();
    cites.dedup();
    let tuple = |items: &[Expr]| ctx.claim_call(BuiltinFunction::Tuple, items);
    let mut payload = Vec::with_capacity(steps.len());
    for step in steps {
        let mut indices = Vec::with_capacity(step.theorems.len());
        for theorem in &step.theorems {
            let index = cites.binary_search(theorem).unwrap_or_default();
            indices.push(ctx.integer(Integer::from_i64(index as i64))?);
        }
        payload.push(tuple(&[
            ctx.function_value(step.function)?,
            tuple(&step.arguments)?,
            step.output,
            tuple(&step_conditions(ctx, step)?)?,
            tuple(&indices)?,
        ])?);
    }
    Ok(Certificate {
        kind,
        claim,
        payload,
        cites,
    })
}

/// Reads the steps back out of a `rewrite_chain` certificate.
pub fn rewrite_chain_steps(
    ctx: &Ctx<'_>,
    certificate: &Certificate,
) -> Result<Vec<ConstructionStep>, Error> {
    if Some(certificate.kind) != ctx.registry().certificate_kind(REWRITE_CHAIN) {
        return Err(malformed("it is of another kind"));
    }
    let (_, steps) = chain_payload(ctx, certificate)?;
    steps
        .iter()
        .map(|&entry| read_step(ctx, entry, &certificate.cites))
        .collect()
}

/// The optional identity and the subsequent step entries. A four-element
/// header is unambiguous: every step is a five-element tuple.
pub(crate) fn chain_payload<'a>(
    ctx: &Ctx<'_>,
    certificate: &'a Certificate,
) -> Result<(Option<[Expr; 2]>, &'a [Expr]), Error> {
    // Legacy construction could move either operand's guards here. The
    // outer guard list no longer records which operand it came from, so
    // there is no sound migration to an equation of partial values.
    if matches!(ctx.view(certificate.claim)?, NodeView::Guarded { .. }) {
        return Err(malformed(
            "outer guards do not identify which operand they restrict",
        ));
    }
    let payload = certificate.payload.as_slice();
    if let Some((&header, steps)) = payload.split_first()
        && let Ok(&[left, right, left_guards, right_guards]) = tuple_items(ctx, header)
    {
        let left = ctx.guarded(left, tuple_items(ctx, left_guards)?)?;
        let right = ctx.guarded(right, tuple_items(ctx, right_guards)?)?;
        if ctx.claim_call(BuiltinFunction::Equal, &[left, right])? != certificate.claim {
            return Err(malformed("the identity does not match its claim"));
        }
        Ok((Some([left, right]), steps))
    } else {
        Ok((None, payload))
    }
}

fn tuple_items<'w>(ctx: &Ctx<'w>, e: Expr) -> Result<&'w [Expr], Error> {
    match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Tuple.id() => Ok(arguments),
        _ => Err(malformed("a step is not a tuple")),
    }
}

fn read_step(ctx: &Ctx<'_>, entry: Expr, cites: &[RuleTheorem]) -> Result<ConstructionStep, Error> {
    let [function, arguments, output, own_conditions, indices] = tuple_items(ctx, entry)? else {
        return Err(malformed("a step does not have five parts"));
    };
    let NodeView::Function(function) = ctx.view(*function)? else {
        return Err(malformed("a step's first part is not a function"));
    };
    let conditions = tuple_items(ctx, *own_conditions)?.to_vec();
    let mut theorems = Vec::new();
    for &index in tuple_items(ctx, *indices)? {
        let NodeView::Integer(index) = ctx.view(index)? else {
            return Err(malformed("a theorem index is not an integer"));
        };
        let theorem = index
            .to_i64()
            .and_then(|index| cites.get(usize::try_from(index).ok()?))
            .ok_or_else(|| malformed("a theorem index is out of range"))?;
        theorems.push(theorem.clone());
    }
    Ok(ConstructionStep {
        function,
        arguments: tuple_items(ctx, *arguments)?.to_vec(),
        output: *output,
        conditions,
        assumed: Vec::new(),
        theorems,
    })
}

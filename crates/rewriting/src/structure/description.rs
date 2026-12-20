//! A value's current facts, not a replay of the operation that produced it.

use std::fmt::Write as _;

use verin_kernel::{Ctx, Error, ErrorKind, Expr, FactBits, NodeView, StandardDomain as D, Value};

pub(crate) fn describe(ctx: &Ctx<'_>, e: Expr) -> Result<String, Error> {
    let print_form = |e, form| match ctx.call_named("to_text", &[Value::Expr(e), form])? {
        Value::Text(text) => Ok(text),
        _ => Err(Error::new(
            ErrorKind::Internal,
            "to_text did not return text",
        )),
    };
    let print = |e| print_form(e, Value::Nothing);
    let code = |e| print_form(e, Value::Text("code".into()));
    let e = ctx.force_tree(e)?;
    let number = crate::numeric_presentation::read(ctx, e)?;
    let mut text = match &number {
        Some(number) => number.text.clone().map_or_else(|| code(e), Ok)?,
        None => print(e)?,
    };
    let (body, guards) = match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => (value, conditions),
        _ => (e, &[][..]),
    };
    let facts = ctx.facts(e)?;
    let kind = if let Some(number) = &number {
        if number.enclosure.is_some() {
            "approximation"
        } else {
            "float"
        }
    } else if facts.domain.shape.is_some() {
        "matrix"
    } else {
        match ctx.view(body)? {
            NodeView::Integer(_) => "integer",
            NodeView::Rational(_) => "rational",
            NodeView::Symbol(_) => "symbol",
            NodeView::Function(_) | NodeView::Lambda { .. } => "function",
            NodeView::Operator { .. } => "operator",
            NodeView::Call { .. } | NodeView::Apply { .. } => "call",
            _ => "expression",
        }
    };
    write!(text, "\nKind: {kind}").expect("write to String");
    if let Some(number) = &number {
        let precision = number.precision;
        let unit = if precision < 0 {
            "significant decimal digits"
        } else {
            "bits"
        };
        write!(
            text,
            "\nPrecision: {} {unit}\nExact form: {}",
            precision.unsigned_abs(),
            code(e)?
        )
        .expect("write to String");
        if let Some(interval) = number.enclosure {
            write!(text, "\nEnclosure: {}", print(interval)?).expect("write to String");
        }
        if number.outside_binary64 {
            text.push_str("\nDisplay: outside binary64 range");
        } else if number.text.is_none() {
            text.push_str("\nDisplay: the enclosure could not decide a decimal display");
        }
    }
    if let Some(shape) = &facts.domain.shape {
        let dimensions = shape
            .0
            .iter()
            .copied()
            .map(print)
            .collect::<Result<Vec<_>, _>>()?;
        write!(text, "\nShape: {}", dimensions.join(" × ")).expect("write to String");
    }
    let domain = if let Some(custom) = facts.domain.custom {
        print(custom)?
    } else {
        let names = [
            (D::NATURALS, "Naturals"),
            (D::INTEGERS, "Integers"),
            (D::RATIONALS, "Rationals"),
            (D::REALS, "Reals"),
            (D::COMPLEXES, "Complexes"),
            (D::EXTENDED_REALS, "ExtendedReals"),
            (D::EXTENDED_COMPLEXES, "ExtendedComplexes"),
        ];
        names
            .into_iter()
            .find_map(|(flag, name)| facts.domain.standard.contains(flag).then_some(name))
            .unwrap_or("not determined")
            .to_owned()
    };
    let label = if facts.domain.shape.is_some() && facts.domain.custom.is_none() {
        "Entry domain"
    } else {
        "Domain"
    };
    write!(text, "\n{label}: {domain}").expect("write to String");
    let mut properties = Vec::new();
    if facts.is_finite_scalar() {
        properties.push("finite scalar");
    }
    let sign = [
        (FactBits::ZERO, "zero"),
        (FactBits::POSITIVE, "positive"),
        (FactBits::NEGATIVE, "negative"),
        (FactBits::NONNEGATIVE, "nonnegative"),
        (FactBits::NONPOSITIVE, "nonpositive"),
        (FactBits::NONZERO, "nonzero"),
    ];
    if let Some(sign) = sign
        .into_iter()
        .find_map(|(flag, name)| facts.bits.contains(flag).then_some(name))
    {
        properties.push(sign);
    }
    if !properties.is_empty() {
        write!(text, "\nFacts: {}", properties.join(", ")).expect("write to String");
    }
    if !guards.is_empty() {
        text.push_str("\nGuards:");
        for &guard in guards {
            write!(text, "\n- {}", print(guard)?).expect("write to String");
        }
    }
    // A bare expression carries no claim/checker transcript. This is not
    // a claim that an operation could not produce separate evidence.
    text.push_str("\nEvidence: no evidence attached to this value");
    for entry in super::incomplete_parts(ctx, e)? {
        let part = print(entry.part)?;
        write!(
            text,
            "\nIncomplete: {part} ({}). {}",
            entry.reason, entry.hint
        )
        .expect("write to String");
        for attempt in entry.attempts(ctx)? {
            if let Value::List(fields) = attempt
                && let [
                    Value::Text(method),
                    Value::Text(outcome),
                    Value::Text(reason),
                ] = fields.as_slice()
            {
                write!(text, "\n- {method}: {outcome} — {reason}").expect("write to String");
            }
        }
    }
    Ok(text)
}

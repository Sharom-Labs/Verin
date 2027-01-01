//! The recorded-steps format, tag `STEP`, version 1.
//!
//! After the header: the expression table, then the step count and each
//! step, introduced by a tag byte:
//!
//! - 0, an operation call: the operation's exact name, the count and the
//!   input values, the output value, the rule (0, or 1 and a theorem
//!   name), and the certificate (0, or 1 and a certificate as in `CERT`,
//!   without header or table).
//! - 1, a construction: the function (name and decorations), the count and
//!   argument nodes, the output node, the count and condition nodes, the
//!   count and assumed facts, and the count and cited theorem names.
//!
//! A value is a tag byte and its content: 0 expression (node), 1 boolean
//! (one byte), 2 truth (0 true, 1 false, 2 unknown, 3 unknown with an
//! incomplete expression node), 3 integer, 4 text,
//! 5 list (count, then values), 6 certificate (as above), 7 nothing.
//!
//! An assumed fact is the node, the standard-domain bits (`u16`,
//! little-endian), the fact bits (`u32`, little-endian), and the custom
//! domain (0, or 1 and a node). Facts with a shape or fact-slot values
//! cannot be written in version 1.

use verin_kernel::{
    ConstructionStep, Ctx, DomainFact, Error, Expr, FactBits, Facts, RuleTheorem, StandardDomain,
    Step, Truth, Value,
};

use super::certificate::{read_body, write_body};
use super::expressions::{ExpressionReader, ExpressionWriter, list, optional_number};
use super::primitives::{Decoder, Encoder};
use super::{STEPS_TAG, STEPS_VERSION, body, header, invalid};
use crate::RecordedStep;

/// Encodes recorded steps as versioned bytes.
pub fn write_steps(ctx: &Ctx<'_>, steps: &[RecordedStep]) -> Result<Vec<u8>, Error> {
    let mut writer = ExpressionWriter::new(ctx);
    let mut out = Encoder::default();
    out.length(steps.len());
    for step in steps {
        write_step(ctx, &mut writer, &mut out, step)?;
    }
    let mut bytes = header(STEPS_TAG, STEPS_VERSION);
    bytes.extend_from_slice(&writer.finish());
    bytes.extend_from_slice(&out.bytes);
    Ok(bytes)
}

/// Decodes recorded steps into this workspace.
pub fn read_steps(ctx: &Ctx<'_>, bytes: &[u8]) -> Result<Vec<RecordedStep>, Error> {
    let mut input = Decoder::new(body(bytes, STEPS_TAG, STEPS_VERSION)?);
    let reader = ExpressionReader::read(ctx, &mut input)?;
    let count = input.length()?;
    // Grown as steps are read: one is a few bytes in the input and hundreds
    // in memory, so the count alone must not decide the allocation.
    let mut steps = Vec::new();
    for _ in 0..count {
        steps.push(read_step(ctx, &reader, &mut input)?);
    }
    input.finish()?;
    Ok(steps)
}

pub(super) fn write_step(
    ctx: &Ctx<'_>,
    writer: &mut ExpressionWriter<'_, '_>,
    out: &mut Encoder,
    step: &RecordedStep,
) -> Result<(), Error> {
    match step {
        RecordedStep::Operation(step) => write_operation(ctx, writer, out, step),
        RecordedStep::Construction(step) => write_construction(writer, out, step),
    }
}

pub(super) fn read_step(
    ctx: &Ctx<'_>,
    reader: &ExpressionReader,
    input: &mut Decoder<'_>,
) -> Result<RecordedStep, Error> {
    Ok(match input.byte()? {
        0 => RecordedStep::Operation(read_operation(ctx, reader, input)?),
        1 => RecordedStep::Construction(read_construction(ctx, reader, input)?),
        tag => return Err(invalid(format!("step tag {tag} is unknown"))),
    })
}

fn write_operation(
    ctx: &Ctx<'_>,
    writer: &mut ExpressionWriter<'_, '_>,
    out: &mut Encoder,
    step: &Step,
) -> Result<(), Error> {
    out.byte(0);
    out.text(ctx.registry().operation_name(step.operation));
    out.length(step.inputs.len());
    for input in &step.inputs {
        write_value(ctx, writer, out, input)?;
    }
    write_value(ctx, writer, out, &step.output)?;
    out.optional_text(step.rule.as_ref().map(|rule| rule.0.as_ref()));
    match &step.certificate {
        None => out.byte(0),
        Some(certificate) => {
            out.byte(1);
            write_body(ctx, writer, out, certificate)?;
        }
    }
    Ok(())
}

fn read_operation(
    ctx: &Ctx<'_>,
    reader: &ExpressionReader,
    input: &mut Decoder<'_>,
) -> Result<Step, Error> {
    let name = input.text()?;
    let operation = ctx
        .operation(&name)
        .ok_or_else(|| invalid(format!("the operation '{name}' is not registered")))?;
    let count = input.length()?;
    let inputs = (0..count)
        .map(|_| read_value(ctx, reader, input))
        .collect::<Result<_, Error>>()?;
    let output = read_value(ctx, reader, input)?;
    let rule = input.optional_text()?.map(|name| RuleTheorem(name.into()));
    let certificate = match input.byte()? {
        0 => None,
        1 => Some(read_body(ctx, reader, input)?),
        _ => return Err(invalid("an optional certificate has an invalid marker")),
    };
    Ok(Step {
        operation,
        inputs,
        output,
        rule,
        certificate,
    })
}

fn write_construction(
    writer: &mut ExpressionWriter<'_, '_>,
    out: &mut Encoder,
    step: &ConstructionStep,
) -> Result<(), Error> {
    let arguments = writer.numbers_of(&step.arguments)?;
    let output = writer.number(step.output)?;
    let conditions = writer.numbers_of(&step.conditions)?;
    let mut assumed = Vec::with_capacity(step.assumed.len());
    for (e, facts) in &step.assumed {
        if facts.domain.shape.is_some() || !facts.slots.is_empty() {
            return Err(invalid(
                "facts with a shape or fact-slot values cannot be written in format version 1",
            ));
        }
        let custom = facts.domain.custom.map(|c| writer.number(c)).transpose()?;
        assumed.push((writer.number(*e)?, facts, custom));
    }
    out.byte(1);
    writer.function(out, step.function)?;
    list(out, &arguments);
    out.unsigned(output);
    list(out, &conditions);
    out.length(assumed.len());
    for (e, facts, custom) in assumed {
        out.unsigned(e);
        out.bytes
            .extend_from_slice(&facts.domain.standard.0.to_le_bytes());
        out.bytes.extend_from_slice(&facts.bits.0.to_le_bytes());
        optional_number(out, custom);
    }
    out.length(step.theorems.len());
    for theorem in &step.theorems {
        out.text(&theorem.0);
    }
    Ok(())
}

fn read_construction(
    ctx: &Ctx<'_>,
    reader: &ExpressionReader,
    input: &mut Decoder<'_>,
) -> Result<ConstructionStep, Error> {
    let function = ExpressionReader::function(ctx, input)?;
    let arguments = reader.expressions(input)?;
    let output = reader.expression(input)?;
    let conditions = reader.expressions(input)?;
    let count = input.length()?;
    let mut assumed: Vec<(Expr, Facts)> = Vec::new();
    for _ in 0..count {
        let e = reader.expression(input)?;
        let standard = StandardDomain(u16::from_le_bytes(input.fixed()?));
        let bits = FactBits(u32::from_le_bytes(input.fixed()?));
        let custom = reader.optional_expression(input)?;
        let facts = Facts {
            domain: DomainFact {
                standard,
                shape: None,
                custom,
            },
            bits,
            slots: Vec::new(),
        };
        assumed.push((e, facts));
    }
    let count = input.length()?;
    let theorems = (0..count)
        .map(|_| Ok(RuleTheorem(input.text()?.into())))
        .collect::<Result<_, Error>>()?;
    Ok(ConstructionStep {
        function,
        arguments,
        output,
        conditions,
        assumed,
        theorems,
    })
}

// Lists are owned trees, unlike expression handles. Bound both directions
// so a successful read is also safe to clone and drop on a worker.
const VALUE_DEPTH: usize = verin_kernel::MAX_CONTAINER_DEPTH;

pub(super) fn write_value(
    ctx: &Ctx<'_>,
    writer: &mut ExpressionWriter<'_, '_>,
    out: &mut Encoder,
    value: &Value,
) -> Result<(), Error> {
    write_nested(ctx, writer, out, value, 0)
}

fn write_nested(
    ctx: &Ctx<'_>,
    writer: &mut ExpressionWriter<'_, '_>,
    out: &mut Encoder,
    value: &Value,
    depth: usize,
) -> Result<(), Error> {
    if depth > VALUE_DEPTH || (depth == VALUE_DEPTH && matches!(value, Value::List(_))) {
        return Err(invalid("value nesting exceeds the supported list depth"));
    }
    match value {
        Value::Expr(e) => {
            let number = writer.number(*e)?;
            out.byte(0);
            out.unsigned(number);
        }
        Value::Bool(value) => {
            out.byte(1);
            out.byte(u8::from(*value));
        }
        Value::Truth(truth) => {
            out.byte(2);
            match truth {
                Truth::True => out.byte(0),
                Truth::False => out.byte(1),
                Truth::Unknown => out.byte(2),
                Truth::UnknownWith(part) => {
                    let number = writer.number(*part)?;
                    out.byte(3);
                    out.unsigned(number);
                }
            }
        }
        Value::Integer(value) => {
            out.byte(3);
            out.integer(value);
        }
        Value::Text(text) => {
            out.byte(4);
            out.text(text);
        }
        Value::List(items) => {
            out.byte(5);
            out.length(items.len());
            for item in items {
                write_nested(ctx, writer, out, item, depth + 1)?;
            }
        }
        Value::Certificate(certificate) => {
            out.byte(6);
            write_body(ctx, writer, out, certificate)?;
        }
        Value::Nothing => out.byte(7),
        Value::CostFunction(_) => return Err(invalid("a host cost function cannot be serialized")),
    }
    Ok(())
}

pub(super) fn read_value(
    ctx: &Ctx<'_>,
    reader: &ExpressionReader,
    input: &mut Decoder<'_>,
) -> Result<Value, Error> {
    read_nested(ctx, reader, input, 0)
}

pub(super) fn read_nested(
    ctx: &Ctx<'_>,
    reader: &ExpressionReader,
    input: &mut Decoder<'_>,
    depth: usize,
) -> Result<Value, Error> {
    let tag = input.byte()?;
    if depth > VALUE_DEPTH || (depth == VALUE_DEPTH && tag == 5) {
        return Err(invalid("value nesting exceeds the supported list depth"));
    }
    Ok(match tag {
        0 => Value::Expr(reader.expression(input)?),
        1 => match input.byte()? {
            0 => Value::Bool(false),
            1 => Value::Bool(true),
            _ => return Err(invalid("a boolean is neither 0 nor 1")),
        },
        2 => Value::Truth(match input.byte()? {
            0 => Truth::True,
            1 => Truth::False,
            2 => Truth::Unknown,
            3 => Truth::UnknownWith(reader.expression(input)?),
            _ => return Err(invalid("a truth value is unknown")),
        }),
        3 => Value::Integer(input.integer()?),
        4 => Value::Text(input.text()?),
        5 => {
            let count = input.length()?;
            Value::List(
                (0..count)
                    .map(|_| read_nested(ctx, reader, input, depth + 1))
                    .collect::<Result<_, Error>>()?,
            )
        }
        6 => Value::Certificate(Box::new(read_body(ctx, reader, input)?)),
        7 => Value::Nothing,
        tag => return Err(invalid(format!("value tag {tag} is unknown"))),
    })
}

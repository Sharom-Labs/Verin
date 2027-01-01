use std::sync::Arc;

use verin_checking::{RecordedStep, record, rewrite_chain};
use verin_execution::Run;
use verin_format::{
    CERTIFICATE_TAG, CERTIFICATE_VERSION, MAGIC, ValueReader, ValueWriter, body, header,
    read_certificate, read_steps, write_certificate, write_steps,
};
use verin_kernel::*;

use crate::support::*;

/// A certificate exercising every node kind version 1 writes.
fn sample(ctx: &Ctx<'_>) -> Result<Certificate, Error> {
    let x = symbol(ctx, "x");
    let decorated = ctx.symbol(
        "y",
        SymbolOptions {
            decorations: Decorations {
                over: vec![Mark::Hat],
                primes: 1,
                left_subscript: Some("0".into()),
                ..Decorations::default()
            },
            domain: None,
        },
    )?;
    let t = member(ctx, "t", "Reals");
    let big = ctx.integer(Integer::from_i128(-(1i128 << 100)))?;
    let inverse = ctx.power(x, int(ctx, -1))?;
    let quotient = ctx.multiply(x, inverse)?; // 1, guarded by x ≠ 0
    let lambda = ctx.lambda(1, ctx.add(ctx.slot(0)?, t)?)?;
    let applied = ctx.apply(decorated, &[x])?;
    let sum = ctx.add(ctx.add(big, fraction(ctx, -3, 7))?, applied)?;
    let claim = relation(ctx, BuiltinFunction::Equal, sum, quotient);
    let step = ConstructionStep {
        function: BuiltinFunction::Multiply.id(),
        arguments: vec![x, inverse],
        output: int(ctx, 1),
        conditions: vec![relation(ctx, BuiltinFunction::NotEqual, x, int(ctx, 0))],
        assumed: Vec::new(),
        theorems: vec![theorem("Verin.Rules.cancelInverse")],
    };
    let mut certificate = rewrite_chain(ctx, claim, &[step])?;
    certificate.payload.push(lambda);
    Ok(certificate)
}

#[test]
fn certificates_round_trip_and_rewrite_to_the_same_bytes() {
    with_ctx(|ctx| {
        let certificate = sample(ctx)?;
        let bytes = write_certificate(ctx, &certificate)?;
        assert_eq!(bytes[..8], MAGIC);
        assert_eq!(bytes[8..12], CERTIFICATE_TAG);
        assert_eq!(bytes[12..16], CERTIFICATE_VERSION.to_le_bytes());
        assert_eq!(read_certificate(ctx, &bytes)?, certificate);
        assert_eq!(
            write_certificate(ctx, &read_certificate(ctx, &bytes)?)?,
            bytes
        );
        Ok(())
    });
}

#[test]
fn the_bytes_do_not_depend_on_the_workspace() {
    let first = with_ctx(|ctx| write_certificate(ctx, &sample(ctx)?));
    // A second workspace that interned other things first.
    let test = verin_test_support::start();
    let workspace = Workspace::new(registry());
    test.track_engine_memory(workspace.engine_memory());
    let run = Run::unlimited();
    let again = workspace
        .run(Arc::new(Settings::default()), &run, |ctx| {
            symbol(ctx, "unrelated");
            let certificate = read_certificate(ctx, &first)?;
            write_certificate(ctx, &certificate)
        })
        .unwrap();
    assert_eq!(again, first);
    drop(workspace);
    test.finish();
}

#[test]
fn readers_reject_other_formats_versions_and_damaged_bytes() {
    with_ctx(|ctx| {
        let bytes = write_certificate(ctx, &sample(ctx)?)?;
        let rejected = |bytes: &[u8]| {
            matches!(
                read_certificate(ctx, bytes),
                Err(Error {
                    kind: ErrorKind::InvalidArgument { .. },
                    ..
                })
            )
        };
        let mut version = bytes.clone();
        version[12] = 2;
        let message = read_certificate(ctx, &version).unwrap_err().message;
        assert!(message.contains("version 2"), "{message}");
        let mut tag = bytes.clone();
        tag[8..12].copy_from_slice(b"STEP");
        assert!(rejected(&tag));
        assert!(rejected(&bytes[1..]));
        assert!(rejected(&bytes[..bytes.len() - 1]));
        let mut longer = bytes.clone();
        longer.push(0);
        assert!(rejected(&longer));
        assert!(read_steps(ctx, &bytes).is_err());
        Ok(())
    });
}

/// A count is checked against the bytes after it, not the whole input.
#[test]
fn a_count_larger_than_the_bytes_left_is_refused() {
    with_ctx(|ctx| {
        // An empty expression table, twenty bytes, then a list (value tag
        // 5) of ten items with two bytes left.
        let mut writer = ValueWriter::new(ctx);
        writer.bytes(&[0; 20]);
        for byte in [5, 10, 7, 7] {
            writer.byte(byte);
        }
        let bytes = writer.finish();
        let mut reader = ValueReader::new(ctx, &bytes)?;
        assert_eq!(reader.bytes()?, [0; 20]);
        let message = reader.value(ctx).unwrap_err().message;
        assert!(message.contains("a length is larger"), "{message}");
        // As many items as bytes left is fine: two times nothing (tag 7).
        let mut writer = ValueWriter::new(ctx);
        for byte in [5, 2, 7, 7] {
            writer.byte(byte);
        }
        let bytes = writer.finish();
        let mut reader = ValueReader::new(ctx, &bytes)?;
        assert_eq!(
            reader.value(ctx)?,
            Value::List(vec![Value::Nothing, Value::Nothing])
        );
        reader.finish()
    });
}

#[test]
fn recorded_steps_round_trip_with_their_assumed_facts() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let root = ctx.power(ctx.power(x, int(ctx, 2))?, fraction(ctx, 1, 2))?;
        let condition = relation(ctx, BuiltinFunction::GreaterOrEqual, x, int(ctx, 0));
        let (result, recording) = record(ctx, |ctx| assume(ctx, root, condition));
        result?;
        let steps = recording.steps();
        assert!(steps.iter().any(|step| matches!(
            step,
            verin_checking::RecordedStep::Construction(step) if !step.assumed.is_empty()
        )));
        let bytes = write_steps(ctx, &steps)?;
        assert_eq!(read_steps(ctx, &bytes)?, steps);
        assert_eq!(write_steps(ctx, &read_steps(ctx, &bytes)?)?, bytes);
        Ok(())
    });
}

#[test]
fn value_bodies_round_trip_fields_in_order() {
    with_ctx(|ctx| {
        let certificate = sample(ctx)?;
        let x = symbol(ctx, "x");
        let values = [
            Value::Expr(certificate.claim),
            Value::List(vec![Value::Truth(Truth::Unknown), Value::Text("t".into())]),
            Value::Certificate(Box::new(certificate.clone())),
        ];
        let step = RecordedStep::Operation(Step {
            operation: ctx.operation("simplify").unwrap(),
            inputs: vec![Value::Expr(x)],
            output: Value::Expr(x),
            rule: None,
            certificate: None,
        });
        let mut writer = ValueWriter::new(ctx);
        writer.text("label");
        for value in &values {
            writer.value(value)?;
        }
        writer.expression(x)?;
        writer.step(&step)?;
        writer.unsigned(300);
        writer.bytes(b"nested");
        let mut bytes = header(*b"TEST", 7);
        bytes.extend_from_slice(&writer.finish());

        let mut reader = ValueReader::new(ctx, body(&bytes, *b"TEST", 7)?)?;
        assert_eq!(reader.text()?, "label");
        for value in &values {
            assert_eq!(&reader.value(ctx)?, value);
        }
        assert_eq!(reader.expression()?, x);
        assert_eq!(reader.step(ctx)?, step);
        assert_eq!(reader.unsigned()?, 300);
        assert_eq!(reader.bytes()?, b"nested");
        reader.finish()?;
        assert!(body(&bytes, *b"TEST", 8).is_err());
        assert!(body(&bytes, *b"CERT", 7).is_err());
        Ok(())
    });
}

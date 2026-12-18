//! The certificate format, tag `CERT`, version 1.
//!
//! After the header: the expression table, then the certificate:
//!
//! 1. the kind's exact name (string) and its payload format version
//!    (variable-length integer);
//! 2. the claim (node number);
//! 3. the payload: count, then node numbers;
//! 4. the cited theorems: count, then full names (strings), in order.
//!
//! Strings are a byte length then UTF-8. Writing the same certificate
//! always gives the same bytes.

use verin_kernel::{Certificate, Ctx, Error, RuleTheorem};

use super::expressions::{ExpressionReader, ExpressionWriter, list};
use super::primitives::{Decoder, Encoder};
use super::{CERTIFICATE_TAG, CERTIFICATE_VERSION, body, header, invalid};

/// Encodes a certificate as versioned bytes.
pub fn write_certificate(ctx: &Ctx<'_>, certificate: &Certificate) -> Result<Vec<u8>, Error> {
    let mut writer = ExpressionWriter::new(ctx);
    let mut out = Encoder::default();
    write_body(ctx, &mut writer, &mut out, certificate)?;
    let mut bytes = header(CERTIFICATE_TAG, CERTIFICATE_VERSION);
    bytes.extend_from_slice(&writer.finish());
    bytes.extend_from_slice(&out.bytes);
    Ok(bytes)
}

/// Decodes a certificate into this workspace. The kind must be registered
/// with the same payload format version.
pub fn read_certificate(ctx: &Ctx<'_>, bytes: &[u8]) -> Result<Certificate, Error> {
    let mut input = Decoder::new(body(bytes, CERTIFICATE_TAG, CERTIFICATE_VERSION)?);
    let reader = ExpressionReader::read(ctx, &mut input)?;
    let certificate = read_body(ctx, &reader, &mut input)?;
    input.finish()?;
    Ok(certificate)
}

pub(crate) fn write_body(
    ctx: &Ctx<'_>,
    writer: &mut ExpressionWriter<'_, '_>,
    out: &mut Encoder,
    certificate: &Certificate,
) -> Result<(), Error> {
    let kind = ctx
        .registry()
        .certificate_kind_descriptor(certificate.kind)
        .ok_or_else(|| invalid("the certificate's kind is not registered"))?;
    out.text(&kind.name);
    out.unsigned(u64::from(kind.format_version));
    out.unsigned(writer.number(certificate.claim)?);
    let payload = writer.numbers_of(&certificate.payload)?;
    list(out, &payload);
    out.length(certificate.cites.len());
    for theorem in &certificate.cites {
        out.text(&theorem.0);
    }
    Ok(())
}

pub(crate) fn read_body(
    ctx: &Ctx<'_>,
    reader: &ExpressionReader,
    input: &mut Decoder<'_>,
) -> Result<Certificate, Error> {
    let name = input.text()?;
    let version = input.unsigned()?;
    let kind = ctx
        .registry()
        .certificate_kind(&name)
        .ok_or_else(|| invalid(format!("the certificate kind '{name}' is not registered")))?;
    let expected = ctx
        .registry()
        .certificate_kind_descriptor(kind)
        .map(|descriptor| u64::from(descriptor.format_version));
    if expected != Some(version) {
        return Err(invalid(format!(
            "this is version {version} of the '{name}' payload; this build reads version {}",
            expected.unwrap_or_default()
        )));
    }
    let claim = reader.expression(input)?;
    let payload = reader.expressions(input)?;
    let count = input.length()?;
    let cites = (0..count)
        .map(|_| Ok(RuleTheorem(input.text()?.into())))
        .collect::<Result<_, Error>>()?;
    Ok(Certificate {
        kind,
        claim,
        payload,
        cites,
    })
}

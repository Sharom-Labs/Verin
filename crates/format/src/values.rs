//! Building blocks for formats defined in other crates (save files and the
//! disk cache in `verin-storage`): a body that starts with one expression
//! table, followed by fields the caller writes in its own order. Values and
//! steps are encoded exactly as in `STEP`, so every format shares one
//! encoding of expressions, values, certificates, and steps.

use verin_kernel::{Ctx, Error, Expr, Value};

use super::expressions::{ExpressionReader, ExpressionWriter};
use super::primitives::{Decoder, Encoder};
use super::steps::{read_step, read_value, write_step, write_value};
use crate::RecordedStep;

/// Writes a body: [`finish`](Self::finish) puts the expression table first,
/// then the fields in the order they were written.
pub struct ValueWriter<'c, 'w> {
    ctx: &'c Ctx<'w>,
    expressions: ExpressionWriter<'c, 'w>,
    out: Encoder,
}

impl<'c, 'w> ValueWriter<'c, 'w> {
    pub fn new(ctx: &'c Ctx<'w>) -> Self {
        ValueWriter {
            ctx,
            expressions: ExpressionWriter::new(ctx),
            out: Encoder::default(),
        }
    }

    /// Enables fresh symbols and operators for versioned storage formats.
    pub fn with_storage_nodes(mut self) -> Self {
        self.expressions.allow_storage_nodes();
        self
    }

    /// A value, as in `STEP`. Pending values cannot be written.
    pub fn value(&mut self, value: &Value) -> Result<(), Error> {
        write_value(self.ctx, &mut self.expressions, &mut self.out, value)
    }

    /// An expression: its node number.
    pub fn expression(&mut self, e: Expr) -> Result<(), Error> {
        let number = self.expressions.number(e)?;
        self.out.unsigned(number);
        Ok(())
    }

    /// A recorded step, as in `STEP` (tag byte included).
    pub fn step(&mut self, step: &RecordedStep) -> Result<(), Error> {
        write_step(self.ctx, &mut self.expressions, &mut self.out, step)
    }

    pub fn byte(&mut self, value: u8) {
        self.out.byte(value);
    }

    /// An unsigned LEB128 integer.
    pub fn unsigned(&mut self, value: u64) {
        self.out.unsigned(value);
    }

    pub fn text(&mut self, value: &str) {
        self.out.text(value);
    }

    /// Bytes with a length prefix (for nested formats).
    pub fn bytes(&mut self, value: &[u8]) {
        self.out.length(value.len());
        self.out.bytes.extend_from_slice(value);
    }

    /// The table, then the fields.
    pub fn finish(self) -> Vec<u8> {
        let mut bytes = self.expressions.finish();
        bytes.extend_from_slice(&self.out.bytes);
        bytes
    }
}

/// Reads a body written by [`ValueWriter`]: the table is rebuilt in the
/// context's workspace when the reader is created (symbols are re-created
/// by name, decorations, and domain, so a conflicting definition raises
/// `NameConflict`), then fields are read in the order they were written.
pub struct ValueReader<'b> {
    expressions: ExpressionReader,
    input: Decoder<'b>,
}

impl<'b> ValueReader<'b> {
    pub fn new(ctx: &Ctx<'_>, body: &'b [u8]) -> Result<Self, Error> {
        let mut input = Decoder::new(body);
        let expressions = ExpressionReader::read(ctx, &mut input)?;
        Ok(ValueReader { expressions, input })
    }

    /// Reads a format version that supports fresh symbols and operators.
    pub fn with_storage_nodes(ctx: &Ctx<'_>, body: &'b [u8]) -> Result<Self, Error> {
        let mut input = Decoder::new(body);
        let expressions = ExpressionReader::read_with_storage_nodes(ctx, &mut input, true)?;
        Ok(ValueReader { expressions, input })
    }

    pub fn value(&mut self, ctx: &Ctx<'_>) -> Result<Value, Error> {
        read_value(ctx, &self.expressions, &mut self.input)
    }

    /// Read a value under containers already entered by the outer format.
    pub fn nested_value(&mut self, ctx: &Ctx<'_>, depth: usize) -> Result<Value, Error> {
        super::steps::read_nested(ctx, &self.expressions, &mut self.input, depth)
    }

    pub fn expression(&mut self) -> Result<Expr, Error> {
        self.expressions.expression(&mut self.input)
    }

    pub fn step(&mut self, ctx: &Ctx<'_>) -> Result<RecordedStep, Error> {
        read_step(ctx, &self.expressions, &mut self.input)
    }

    pub fn byte(&mut self) -> Result<u8, Error> {
        self.input.byte()
    }

    pub fn unsigned(&mut self) -> Result<u64, Error> {
        self.input.unsigned()
    }

    /// A count, checked against the bytes left.
    pub fn length(&mut self) -> Result<usize, Error> {
        self.input.length()
    }

    pub fn text(&mut self) -> Result<String, Error> {
        self.input.text()
    }

    pub fn bytes(&mut self) -> Result<&'b [u8], Error> {
        let length = self.input.length()?;
        self.input.take_slice(length)
    }

    /// Fails if bytes are left over.
    pub fn finish(&self) -> Result<(), Error> {
        self.input.finish()
    }
}

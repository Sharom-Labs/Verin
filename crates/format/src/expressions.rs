//! The expression table: every node an encoded value refers to, each once,
//! children before parents, numbered from 0 in that order. Values refer to
//! nodes by number. Functions and symbols are written by name (plus
//! decorations), never by workspace or registry identifier.
//!
//! Node layout, after a tag byte:
//!
//! | Tag | Node | Fields |
//! |---|---|---|
//! | 0 | integer | integer |
//! | 1 | rational | numerator integer, denominator integer |
//! | 2 | symbol | name, decorations, domain (0, or 1 and a node) |
//! | 3 | function value | function |
//! | 4 | slot | index |
//! | 5 | lambda | arity, body node |
//! | 6 | call | function, count, argument nodes |
//! | 7 | application | head node, count, argument nodes |
//! | 8 | guarded | value node, count, condition nodes |
//! | 9 | fresh symbol (opt-in) | invocation (16-byte LE), local index, decorations, optional domain node |
//! | 10 | operator (opt-in) | optional name, formula node |
//! | 11 | literal proof call | function, count, argument nodes (no rewriting) |
//!
//! A function is its name and decorations. Decorations are: count and
//! marks over, count and marks under (one byte each, in `Mark` declaration
//! order from 0), optional left superscript, optional left subscript, and
//! the number of primes (one byte). Pending values cannot be written; fresh
//! symbols and operators require an enclosing format that opts in.

use verin_kernel::{
    BuiltinFunction, Ctx, Decorations, Error, Expr, FreshOrigin, FunctionId, IdMap, Mark, NodeView,
    SymbolOptions,
};

use super::invalid;
use super::primitives::{Decoder, Encoder};

const MARKS: [Mark; 10] = [
    Mark::Hat,
    Mark::Bar,
    Mark::Tilde,
    Mark::Dot,
    Mark::DoubleDot,
    Mark::Arrow,
    Mark::Check,
    Mark::Breve,
    Mark::Ring,
    Mark::Line,
];

/// Assigns node numbers on first reference and writes the table.
pub(crate) struct ExpressionWriter<'c, 'w> {
    ctx: &'c Ctx<'w>,
    numbers: IdMap<Expr, u64>,
    table: Encoder,
    storage_nodes: bool,
}

impl<'c, 'w> ExpressionWriter<'c, 'w> {
    pub(crate) fn new(ctx: &'c Ctx<'w>) -> Self {
        ExpressionWriter {
            ctx,
            numbers: IdMap::default(),
            table: Encoder::default(),
            storage_nodes: false,
        }
    }

    pub(crate) fn allow_storage_nodes(&mut self) {
        self.storage_nodes = true;
    }

    /// The table: node count, then the nodes.
    pub(crate) fn finish(self) -> Vec<u8> {
        let mut out = Encoder::default();
        out.length(self.numbers.len());
        out.bytes.extend_from_slice(&self.table.bytes);
        out.bytes
    }

    /// The node number of `e`, writing it (and its children) if new.
    pub(crate) fn number(&mut self, e: Expr) -> Result<u64, Error> {
        if let Some(&number) = self.numbers.get(&e) {
            return Ok(number);
        }
        self.ctx.check()?;
        let mut node = Encoder::default();
        match self.ctx.view(e)? {
            NodeView::Integer(value) => {
                node.byte(0);
                node.integer(value);
            }
            NodeView::Rational(value) => {
                node.byte(1);
                node.integer(value.numerator());
                node.integer(value.denominator());
            }
            NodeView::Symbol(id) => {
                let definition = self.ctx.symbol_definition(id)?;
                if definition.fresh.is_some() && !self.storage_nodes {
                    return Err(invalid("this format cannot carry fresh symbols"));
                }
                let domain = definition.domain.map(|d| self.number(d)).transpose()?;
                if let Some(origin) = definition.fresh {
                    node.byte(9);
                    node.bytes
                        .extend_from_slice(&origin.invocation.to_le_bytes());
                    node.unsigned(u64::from(origin.local_index));
                } else {
                    node.byte(2);
                    node.text(definition.name);
                }
                decorations(&mut node, definition.decorations);
                optional_number(&mut node, domain);
            }
            NodeView::Function(function) => {
                node.byte(3);
                self.function(&mut node, function)?;
            }
            NodeView::Slot(index) => {
                node.byte(4);
                node.unsigned(u64::from(index));
            }
            NodeView::Lambda { arity, body } => {
                let body = self.number(body)?;
                node.byte(5);
                node.unsigned(u64::from(arity));
                node.unsigned(body);
            }
            NodeView::Call {
                function,
                arguments,
            } => {
                // The same heads also appear in ordinary expressions. An
                // already-built call always has a literal reading; do not
                // guess which nodes are proof containers from their children.
                let literal = proof_head(function).is_some();
                let arguments = self.numbers_of(arguments)?;
                node.byte(if literal { 11 } else { 6 });
                self.function(&mut node, function)?;
                list(&mut node, &arguments);
            }
            NodeView::Apply { head, arguments } => {
                let head = self.number(head)?;
                let arguments = self.numbers_of(arguments)?;
                node.byte(7);
                node.unsigned(head);
                list(&mut node, &arguments);
            }
            NodeView::Guarded { value, conditions } => {
                let value = self.number(value)?;
                let conditions = self.numbers_of(conditions)?;
                node.byte(8);
                node.unsigned(value);
                list(&mut node, &conditions);
            }
            NodeView::Operator { name, formula } => {
                if !self.storage_nodes {
                    return Err(invalid("this format cannot carry operators"));
                }
                let formula = self.number(formula)?;
                node.byte(10);
                node.byte(u8::from(name.is_some()));
                if let Some(name) = name {
                    node.text(name);
                }
                node.unsigned(formula);
            }
            NodeView::Pending(_) => {
                return Err(invalid(
                    "pending values cannot be written: force them first",
                ));
            }
        }
        let number = self.numbers.len() as u64;
        self.numbers.insert(e, number);
        self.table.bytes.extend_from_slice(&node.bytes);
        Ok(number)
    }

    pub(crate) fn numbers_of(&mut self, items: &[Expr]) -> Result<Vec<u64>, Error> {
        items.iter().map(|&e| self.number(e)).collect()
    }

    pub(crate) fn function(&self, out: &mut Encoder, function: FunctionId) -> Result<(), Error> {
        let descriptor = self
            .ctx
            .registry()
            .function_descriptor(function)
            .ok_or_else(|| invalid("an expression uses a function that is not registered"))?;
        out.text(&descriptor.name);
        decorations(out, &descriptor.decorations);
        Ok(())
    }
}

pub(crate) fn list(out: &mut Encoder, numbers: &[u64]) {
    out.length(numbers.len());
    for &number in numbers {
        out.unsigned(number);
    }
}

pub(crate) fn optional_number(out: &mut Encoder, number: Option<u64>) {
    match number {
        None => out.byte(0),
        Some(number) => {
            out.byte(1);
            out.unsigned(number);
        }
    }
}

fn decorations(out: &mut Encoder, decorations: &Decorations) {
    for marks in [&decorations.over, &decorations.under] {
        out.length(marks.len());
        for mark in marks {
            out.byte(MARKS.iter().position(|m| m == mark).unwrap_or_default() as u8);
        }
    }
    out.optional_text(decorations.left_superscript.as_deref());
    out.optional_text(decorations.left_subscript.as_deref());
    out.byte(decorations.primes);
}

fn read_decorations(input: &mut Decoder<'_>) -> Result<Decorations, Error> {
    let marks = |input: &mut Decoder<'_>| -> Result<Vec<Mark>, Error> {
        let count = input.length()?;
        (0..count)
            .map(|_| {
                MARKS
                    .get(usize::from(input.byte()?))
                    .copied()
                    .ok_or_else(|| invalid("a decoration mark is unknown"))
            })
            .collect()
    };
    Ok(Decorations {
        over: marks(input)?,
        under: marks(input)?,
        left_superscript: input.optional_text()?,
        left_subscript: input.optional_text()?,
        primes: input.byte()?,
    })
}

/// Reads a table back into the workspace, rebuilding every node through
/// the context (so calls are constructed again, as canonical nodes are).
pub(crate) struct ExpressionReader {
    nodes: Vec<Expr>,
    storage_nodes: bool,
}

impl ExpressionReader {
    pub(crate) fn read(ctx: &Ctx<'_>, input: &mut Decoder<'_>) -> Result<Self, Error> {
        Self::read_with_storage_nodes(ctx, input, false)
    }

    pub(crate) fn read_with_storage_nodes(
        ctx: &Ctx<'_>,
        input: &mut Decoder<'_>,
        storage_nodes: bool,
    ) -> Result<Self, Error> {
        let count = input.length()?;
        let mut reader = ExpressionReader {
            nodes: Vec::with_capacity(count),
            storage_nodes,
        };
        for _ in 0..count {
            ctx.check()?;
            let e = reader.node(ctx, input)?;
            reader.nodes.push(e);
        }
        Ok(reader)
    }

    pub(crate) fn expression(&self, input: &mut Decoder<'_>) -> Result<Expr, Error> {
        let number = input.unsigned()?;
        usize::try_from(number)
            .ok()
            .and_then(|number| self.nodes.get(number))
            .copied()
            .ok_or_else(|| invalid("a node number refers past the nodes read so far"))
    }

    pub(crate) fn expressions(&self, input: &mut Decoder<'_>) -> Result<Vec<Expr>, Error> {
        let count = input.length()?;
        (0..count).map(|_| self.expression(input)).collect()
    }

    pub(crate) fn optional_expression(
        &self,
        input: &mut Decoder<'_>,
    ) -> Result<Option<Expr>, Error> {
        match input.byte()? {
            0 => Ok(None),
            1 => Ok(Some(self.expression(input)?)),
            _ => Err(invalid("an optional node has an invalid marker")),
        }
    }

    pub(crate) fn function(ctx: &Ctx<'_>, input: &mut Decoder<'_>) -> Result<FunctionId, Error> {
        let name = input.text()?;
        let decorations = read_decorations(input)?;
        ctx.registry()
            .decorated_function(&name, &decorations)
            .ok_or_else(|| {
                invalid(format!(
                    "these bytes use the function '{name}', which is not registered"
                ))
            })
    }

    fn node(&self, ctx: &Ctx<'_>, input: &mut Decoder<'_>) -> Result<Expr, Error> {
        match input.byte()? {
            0 => ctx.integer(input.integer()?),
            1 => {
                let numerator = input.integer()?;
                let denominator = input.integer()?;
                let value = verin_arithmetic::Rational::new(
                    numerator.clone(),
                    denominator.clone(),
                    ctx.run(),
                )?;
                if value.is_integer()
                    || value.numerator() != &numerator
                    || value.denominator() != &denominator
                {
                    return Err(invalid("a rational is not in lowest terms"));
                }
                ctx.rational(value)
            }
            2 => {
                let name = input.text()?;
                let decorations = read_decorations(input)?;
                let domain = self.optional_expression(input)?;
                ctx.symbol(
                    &name,
                    SymbolOptions {
                        decorations,
                        domain,
                    },
                )
            }
            3 => ctx.function_value(Self::function(ctx, input)?),
            4 => {
                let index = u32::try_from(input.unsigned()?)
                    .map_err(|_| invalid("a slot index is too large"))?;
                ctx.slot(index)
            }
            5 => {
                let arity = u32::try_from(input.unsigned()?)
                    .map_err(|_| invalid("a lambda's arity is too large"))?;
                ctx.lambda(arity, self.expression(input)?)
            }
            6 => {
                let function = Self::function(ctx, input)?;
                let arguments = self.expressions(input)?;
                ctx.construct(function, &arguments)
            }
            7 => {
                let head = self.expression(input)?;
                let arguments = self.expressions(input)?;
                ctx.apply(head, &arguments)
            }
            8 => {
                let value = self.expression(input)?;
                let conditions = self.expressions(input)?;
                ctx.guarded(value, &conditions)
            }
            9 if self.storage_nodes => {
                let invocation = u128::from_le_bytes(input.take_slice(16)?.try_into().unwrap());
                let local_index = u32::try_from(input.unsigned()?)
                    .map_err(|_| invalid("a fresh symbol index is too large"))?;
                let decorations = read_decorations(input)?;
                let domain = self.optional_expression(input)?;
                ctx.restore_fresh_symbol(
                    FreshOrigin {
                        invocation,
                        local_index,
                    },
                    SymbolOptions {
                        decorations,
                        domain,
                    },
                )
            }
            10 if self.storage_nodes => {
                let name = match input.byte()? {
                    0 => None,
                    1 => Some(input.text()?),
                    _ => return Err(invalid("an operator name marker is invalid")),
                };
                ctx.restore_operator(name.as_deref(), self.expression(input)?)
            }
            11 => {
                let function = Self::function(ctx, input)?;
                let head = proof_head(function)
                    .ok_or_else(|| invalid("a literal call is not a proof container"))?;
                ctx.claim_call(head, &self.expressions(input)?)
            }
            tag => Err(invalid(format!("node tag {tag} is unknown"))),
        }
    }
}

fn proof_head(function: FunctionId) -> Option<BuiltinFunction> {
    [
        BuiltinFunction::Equal,
        BuiltinFunction::NotEqual,
        BuiltinFunction::Less,
        BuiltinFunction::LessOrEqual,
        BuiltinFunction::Greater,
        BuiltinFunction::GreaterOrEqual,
        BuiltinFunction::Element,
        BuiltinFunction::Implies,
        BuiltinFunction::ForAll,
        BuiltinFunction::And,
        BuiltinFunction::Tuple,
        BuiltinFunction::True,
        BuiltinFunction::False,
    ]
    .into_iter()
    .find(|head| head.id() == function)
}

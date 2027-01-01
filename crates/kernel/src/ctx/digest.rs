//! Identities that stand alone: of the call a fresh symbol came from, and of
//! an expression named by a marker.
//!
//! A content hash only says where to look, and here there is nothing to look
//! at: a fresh symbol can be read back in another workspace, where the call
//! that made it was never made. So these are SHA-256 digests over the whole
//! contents, every part by the digest of its own contents (never by its
//! content hash). Worked out when first needed: most calls make no fresh
//! symbol.

use std::sync::OnceLock;

use super::hashing::internal;
use crate::hash::{ContentDigest, Words, tag};
use crate::node::Node;
use crate::store::SymbolKey;
use crate::{Ctx, Error, Expr, IdMap, OperationId, Value};

/// The operation call in progress.
pub(crate) struct Invocation<'a> {
    operation: OperationId,
    arguments: &'a [Value],
    digest: OnceLock<u128>,
}

impl<'a> Invocation<'a> {
    pub(crate) fn new(operation: OperationId, arguments: &'a [Value]) -> Invocation<'a> {
        Invocation {
            operation,
            arguments,
            digest: OnceLock::new(),
        }
    }
}

/// The digests of the parts read so far.
type Digests = IdMap<Expr, u128>;

/// Takes no words: to visit what a serialization refers to.
struct Nowhere;

impl Words for Nowhere {
    fn u64(&mut self, _: u64) {}
}

impl Ctx<'_> {
    /// A 128-bit digest of the structure of `e`, equal for two expressions
    /// (here or in another workspace) exactly when they are equal. Unlike
    /// the [content hash](Self::content_hash) it may be used as an identity,
    /// and costs a walk over the whole expression.
    #[doc(hidden)]
    pub fn content_digest(&self, e: Expr) -> Result<u128, Error> {
        self.digest(e, &mut Digests::default())
    }

    /// The identity of the operation call in progress: its name and its
    /// arguments' structure; 0 outside any.
    pub(super) fn invocation_digest(&self) -> Result<u128, Error> {
        let Some(invocation) = self.invocation else {
            return Ok(0);
        };
        if let Some(&digest) = invocation.digest.get() {
            return Ok(digest);
        }
        let mut digests = Digests::default();
        let mut digest = ContentDigest::new(tag::INVOCATION);
        digest.text(self.registry().operation_name(invocation.operation));
        digest.length(invocation.arguments.len());
        for argument in invocation.arguments {
            self.write_value(&mut digest, argument, &mut |digest, e| {
                digest.u128(self.digest(e, &mut digests)?);
                Ok(())
            })?;
        }
        Ok(*invocation.digest.get_or_init(|| digest.finish()))
    }

    /// The identity of what `parts` distinguish within the operation call in
    /// progress.
    pub(super) fn invocation_digest_apart(&self, parts: &[Expr]) -> Result<u128, Error> {
        let mut digests = Digests::default();
        let mut digest = ContentDigest::new(tag::APART);
        digest.u128(self.invocation_digest()?);
        digest.length(parts.len());
        for &part in parts {
            digest.u128(self.digest(part, &mut digests)?);
        }
        Ok(digest.finish())
    }

    /// Checks that every handle among the arguments of a call is valid here.
    #[inline]
    pub(super) fn check_values(&self, values: &[Value]) -> Result<(), Error> {
        for value in values {
            self.write_value(&mut Nowhere, value, &mut |_, e| self.check_handle(e))?;
        }
        Ok(())
    }

    /// Parts first, without recursion: an expression can be deep.
    fn digest(&self, root: Expr, done: &mut Digests) -> Result<u128, Error> {
        if let Some(&digest) = done.get(&root) {
            return Ok(digest);
        }
        let mut stack = vec![root];
        let mut steps = 0u32;
        while let Some(&e) = stack.last() {
            if done.contains_key(&e) {
                stack.pop();
                continue;
            }
            steps = steps.wrapping_add(1);
            if steps.is_multiple_of(1024) {
                self.check()?;
            }
            let node = &self.record_of(e)?.node;
            let before = stack.len();
            self.write_node(&mut Nowhere, node, &mut |_, part| {
                if !done.contains_key(&part) {
                    stack.push(part);
                }
                Ok(())
            })?;
            if stack.len() > before {
                continue;
            }
            let mut digest = ContentDigest::new(0);
            self.write_node(&mut digest, node, &mut |digest, part| {
                digest.u128(*done.get(&part).ok_or_else(|| internal("missing digest"))?);
                Ok(())
            })?;
            done.insert(e, digest.finish());
            stack.pop();
        }
        done.get(&root)
            .copied()
            .ok_or_else(|| internal("missing digest"))
    }

    /// The contents of a node, with `part` writing each expression in it.
    fn write_node<W: Words, F: FnMut(&mut W, Expr) -> Result<(), Error>>(
        &self,
        out: &mut W,
        node: &Node,
        part: &mut F,
    ) -> Result<(), Error> {
        let mut parts = |out: &mut W, parts: &[Expr]| {
            out.length(parts.len());
            parts.iter().try_for_each(|&e| part(out, e))
        };
        match node {
            Node::Integer(value) => {
                out.byte(tag::INTEGER);
                out.integer(value);
            }
            Node::Rational(value) => {
                out.byte(tag::RATIONAL);
                out.integer(value.numerator());
                out.integer(value.denominator());
            }
            Node::Symbol { id, .. } => {
                let record = self
                    .store()
                    .symbol(*id)
                    .ok_or_else(|| internal("unknown symbol"))?;
                match &record.key {
                    SymbolKey::Named { name, decorations } => {
                        out.byte(tag::NAMED_SYMBOL);
                        out.text(name);
                        out.decorations(decorations);
                    }
                    SymbolKey::Fresh {
                        invocation,
                        local_index,
                        decorations,
                    } => {
                        out.byte(tag::FRESH_SYMBOL);
                        out.u128(*invocation);
                        out.u32(*local_index);
                        out.decorations(decorations);
                    }
                }
                parts(out, record.domain.as_slice())?;
            }
            Node::Function(id) => {
                out.byte(tag::FUNCTION);
                self.write_function(out, *id)?;
            }
            Node::Slot(index) => {
                out.byte(tag::SLOT);
                out.u32(*index);
            }
            Node::Lambda { arity, body } => {
                out.byte(tag::LAMBDA);
                out.u32(*arity);
                part(out, *body)?;
            }
            Node::Call {
                function,
                arguments,
            } => {
                out.byte(tag::CALL);
                self.write_function(out, *function)?;
                parts(out, arguments)?;
            }
            Node::Apply { head, arguments } => {
                out.byte(tag::APPLY);
                parts(out, &[*head])?;
                parts(out, arguments)?;
            }
            Node::Guarded { value, conditions } => {
                out.byte(tag::GUARDED);
                parts(out, &[*value])?;
                parts(out, conditions)?;
            }
            Node::Operator { name, formula } => {
                out.byte(tag::OPERATOR);
                out.byte(u8::from(name.is_some()));
                if let Some(name) = name {
                    out.text(name);
                }
                part(out, *formula)?;
            }
            Node::Pending(id) => {
                out.byte(tag::PENDING);
                let entry = self
                    .store()
                    .pending(*id)
                    .ok_or_else(|| internal("unknown pending value"))?;
                out.text(self.registry().operation_name(entry.spec.operation));
                out.length(entry.spec.arguments.len());
                for argument in &entry.spec.arguments {
                    self.write_value(out, argument, part)?;
                }
                out.result_settings(&entry.spec.settings);
                out.text(entry.unbounded.as_ref().map_or("", |pending| pending.stop));
            }
        }
        Ok(())
    }

    fn write_function<W: Words>(&self, out: &mut W, id: crate::FunctionId) -> Result<(), Error> {
        let descriptor = self
            .registry()
            .function_descriptor(id)
            .ok_or_else(|| internal("unregistered function"))?;
        out.text(&descriptor.name);
        out.decorations(&descriptor.decorations);
        Ok(())
    }
}

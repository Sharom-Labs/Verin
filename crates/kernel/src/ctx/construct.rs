use crate::arguments::Arguments;
use crate::node::Node;
use crate::{
    BuiltinFunction, Commutativity, Construction, Ctx, Error, ErrorKind, Expr, FactBits, Facts,
    FunctionDescriptor, FunctionId, FunctionProperties, Identity, NodeView, RuleOutcome,
};

/// A rule that keeps asking to rebuild is a bug: stop after this many.
const REBUILD_LIMIT: u32 = 64;

impl<'w> Ctx<'w> {
    /// Builds `function(arguments)`: generic canonical form, then the
    /// function's registered rule, then facts and fact slots, then interning,
    /// then guards floated up from the arguments.
    ///
    /// Construction is a function of the function, the arguments' structure,
    /// and their facts (stored, or assumed in a scope): rules must not read
    /// settings or other state. So once constructing `f(a, b)` is known to
    /// give the node `f(a, b)` back unchanged (the rule kept it and required
    /// nothing), the node is *settled* and later constructions of exactly
    /// those arguments return it at once. Inside an assumed-facts scope, and
    /// while recording, construction always runs in full.
    pub fn construct(&self, function: FunctionId, arguments: &[Expr]) -> Result<Expr, Error> {
        let descriptor = self.registered(function)?;
        let reuse = self.assumed.is_none() && !self.settings.recording;
        let mut input_hash = None;
        if reuse {
            let hash = self.call_hash(function, arguments)?;
            if let Some(index) = self.store().find_settled_call(function, arguments, hash) {
                return Ok(self.workspace.handle(index));
            }
            input_hash = Some(hash);
        }
        let input = Input {
            arguments,
            hash: input_hash,
        };
        let properties = descriptor.properties;
        let mut guards = Vec::new();
        // An integer identity is recognized by its node, so it is only
        // interned when the result is the identity itself.
        let identity = match properties.identity {
            Some(Identity::Constant(builtin)) if !properties.holds_arguments => {
                Some(IdentityValue::Expr(self.construct(builtin.id(), &[])?))
            }
            Some(Identity::Integer(value)) if !properties.holds_arguments => {
                Some(IdentityValue::Integer(value))
            }
            _ => None,
        };
        let mut arguments = self.gather(function, &properties, identity, arguments, &mut guards)?;
        let mut rebuilds = 0;
        let result = loop {
            check_arity(descriptor, arguments.len())?;
            if !properties.holds_arguments {
                self.order_arguments(&properties, &mut arguments)?;
                if let Some(identity) = identity {
                    match arguments.as_slice() {
                        [] => break self.identity_value(identity)?,
                        [only] => break *only,
                        _ => {}
                    }
                }
            }
            let Some(rule) = descriptor.construct else {
                break self.intern_call(function, descriptor, arguments, &input, reuse)?;
            };
            let mut construction = Construction {
                ctx: self,
                function,
                arguments,
                guards: Vec::new(),
            };
            let outcome = rule(&mut construction)?;
            let settle = reuse && construction.guards.is_empty();
            guards.append(&mut construction.guards);
            match outcome {
                RuleOutcome::Keep => {
                    let arguments = construction.arguments;
                    break self.intern_call(function, descriptor, arguments, &input, settle)?;
                }
                RuleOutcome::Replace(e) => break e,
                RuleOutcome::Rebuild(new) => {
                    rebuilds += 1;
                    if rebuilds > REBUILD_LIMIT {
                        return Err(Error::new(
                            ErrorKind::Internal,
                            format!(
                                "internal error: the construction rule of '{}' asked to rebuild more than {REBUILD_LIMIT} times; please report this bug",
                                descriptor.name
                            ),
                        ));
                    }
                    arguments = self.gather(function, &properties, identity, &new, &mut guards)?;
                }
            }
        };
        if guards.is_empty() {
            // A guarded result is already in normal form.
            return Ok(result);
        }
        self.guarded(result, &guards)
    }

    /// The arguments with guards stripped (their conditions go to `guards`)
    /// and, unless the function holds its arguments, nested calls of an
    /// associative function flattened and identity elements removed. One
    /// allocation, sized for the result.
    fn gather(
        &self,
        function: FunctionId,
        properties: &FunctionProperties,
        identity: Option<IdentityValue>,
        arguments: &[Expr],
        guards: &mut Vec<Expr>,
    ) -> Result<Arguments, Error> {
        if properties.holds_arguments {
            let mut held = Arguments::with_capacity(arguments.len());
            for &argument in arguments {
                held.push(self.strip_guard(argument, guards)?);
            }
            return Ok(held);
        }
        let flatten = properties.associative;
        let mut count = 0;
        for &argument in arguments {
            count += match &self.record_of(argument)?.node {
                Node::Guarded { value, .. } => self.flattened_len(function, flatten, *value)?,
                node => nested_len(function, flatten, node),
            };
        }
        let mut flat = Arguments::with_capacity(count);
        for &argument in arguments {
            let mut record = self.record_of(argument)?;
            let mut value = argument;
            if let Node::Guarded {
                value: inner,
                conditions,
            } = &record.node
            {
                guards.extend(conditions.iter().copied());
                value = *inner;
                record = self.record_of(value)?;
            }
            match &record.node {
                Node::Call {
                    function: inner,
                    arguments: nested,
                } if flatten && *inner == function => {
                    for &item in nested.iter() {
                        if !self.is_identity(identity, item)? {
                            flat.push(item);
                        }
                    }
                }
                node => {
                    if !identity_node(identity, value, node) {
                        flat.push(value);
                    }
                }
            }
        }
        Ok(flat)
    }

    fn flattened_len(&self, function: FunctionId, flatten: bool, e: Expr) -> Result<usize, Error> {
        Ok(nested_len(function, flatten, &self.record_of(e)?.node))
    }

    fn is_identity(&self, identity: Option<IdentityValue>, e: Expr) -> Result<bool, Error> {
        Ok(match identity {
            None => false,
            Some(_) => identity_node(identity, e, &self.record_of(e)?.node),
        })
    }

    /// Sorts commuting arguments by [`compare`](Self::compare), in place.
    fn order_arguments(
        &self,
        properties: &FunctionProperties,
        arguments: &mut Arguments,
    ) -> Result<(), Error> {
        match properties.commutativity {
            Commutativity::Never => {}
            Commutativity::Always => self.sort(arguments.as_mut_slice()),
            Commutativity::AmongScalars => {
                // Scalars commute with everything, so they move to the front
                // in canonical order; the others keep their relative order.
                let mut all_scalar = true;
                for &argument in arguments.as_slice() {
                    all_scalar &= self.is_scalar(argument)?;
                }
                if all_scalar {
                    self.sort(arguments.as_mut_slice());
                } else {
                    let mut ordered = Arguments::with_capacity(arguments.len());
                    for &argument in arguments.as_slice() {
                        if self.is_scalar(argument)? {
                            ordered.push(argument);
                        }
                    }
                    let scalars = ordered.len();
                    for &argument in arguments.as_slice() {
                        if !self.is_scalar(argument)? {
                            ordered.push(argument);
                        }
                    }
                    self.sort(&mut ordered.as_mut_slice()[..scalars]);
                    *arguments = ordered;
                }
            }
        }
        Ok(())
    }

    fn is_scalar(&self, e: Expr) -> Result<bool, Error> {
        Ok(self.record_of(e)?.facts.bits.contains(FactBits::SCALAR))
    }

    /// Canonical order. (The standard sort detects sorted runs, so sorted
    /// input costs one comparison per pair.)
    fn sort(&self, arguments: &mut [Expr]) {
        arguments.sort_by(|a, b| self.compare(*a, *b));
    }

    fn identity_value(&self, identity: IdentityValue) -> Result<Expr, Error> {
        match identity {
            IdentityValue::Integer(value) => {
                self.integer(cedar_arithmetic::Integer::from_i64(value))
            }
            IdentityValue::Expr(e) => Ok(e),
        }
    }

    fn intern_call(
        &self,
        function: FunctionId,
        descriptor: &'w FunctionDescriptor,
        arguments: Arguments,
        input: &Input<'_>,
        settle: bool,
    ) -> Result<Expr, Error> {
        let hash = match input.hash {
            Some(hash) if arguments.as_slice() == input.arguments => hash,
            _ => self.call_hash(function, arguments.as_slice())?,
        };
        // Look the call up before building its node: an existing call costs
        // no allocation.
        let store = self.store();
        let found = store.find_call(function, arguments.as_slice(), hash);
        if let Some(index) = found {
            if settle {
                store.settle(index);
            }
            return Ok(self.workspace.handle(index));
        }
        let node = Node::Call {
            function,
            arguments: arguments.into_boxed_slice(),
        };
        let e = self.intern_new(node, hash, true, |ctx, node| {
            let Node::Call { arguments, .. } = node else {
                unreachable!()
            };
            let mut facts = match descriptor.facts {
                Some(rule) => rule(ctx, function, arguments),
                None => Facts::default(),
            };
            facts.bits.0 |= ctx.contained_bits(arguments.iter().copied())?;
            if function == BuiltinFunction::Hold.id() {
                facts.bits.0 |= FactBits::HAS_HOLD;
            }
            Ok(facts)
        })?;
        if settle {
            store.settle(e.index());
        }
        Ok(e)
    }

    /// Applies a head to arguments. A function value constructs a call; a
    /// lambda substitutes the arguments for its slots; any other head makes
    /// an application node. Guards float up from the head and arguments.
    pub fn apply(&self, head: Expr, arguments: &[Expr]) -> Result<Expr, Error> {
        let mut guards = Vec::new();
        let head = self.strip_guard(head, &mut guards)?;
        let arguments = self.strip_guards(arguments, &mut guards)?;
        let result = match self.view(head)? {
            NodeView::Function(function) => self.construct(function, &arguments)?,
            NodeView::Lambda { arity, body } => {
                if arity as usize != arguments.len() {
                    return Err(Error::new(
                        ErrorKind::InvalidArgument {
                            parameter: "arguments".into(),
                        },
                        format!(
                            "this function takes {arity} arguments but was given {}",
                            arguments.len()
                        ),
                    ));
                }
                self.substitute_slots(body, &arguments)?
            }
            _ => {
                let node = Node::Apply {
                    head,
                    arguments: arguments.into_boxed_slice(),
                };
                self.intern(node, true, |ctx, node| {
                    let bits = ctx.contained_bits(node.children())?;
                    Ok(Facts {
                        bits: FactBits(bits),
                        ..Facts::default()
                    })
                })?
            }
        };
        self.guarded(result, &guards)
    }

    /// Replaces `slot(i)` by `arguments[i]` and rebuilds through
    /// construction. Nested lambdas are left alone: their slots are their
    /// own. Pending values are left alone too.
    fn substitute_slots(&self, e: Expr, arguments: &[Expr]) -> Result<Expr, Error> {
        let substitute_all = |items: &[Expr]| -> Result<(Vec<Expr>, bool), Error> {
            let mut changed = false;
            let mut out = Vec::with_capacity(items.len());
            for &item in items {
                let new = self.substitute_slots(item, arguments)?;
                changed |= new != item;
                out.push(new);
            }
            Ok((out, changed))
        };
        match self.view(e)? {
            NodeView::Slot(index) => Ok(arguments.get(index as usize).copied().unwrap_or(e)),
            NodeView::Call {
                function,
                arguments: items,
            } => {
                let (new, changed) = substitute_all(items)?;
                if changed {
                    self.construct(function, &new)
                } else {
                    Ok(e)
                }
            }
            NodeView::Apply {
                head,
                arguments: items,
            } => {
                let new_head = self.substitute_slots(head, arguments)?;
                let (new, changed) = substitute_all(items)?;
                if changed || new_head != head {
                    self.apply(new_head, &new)
                } else {
                    Ok(e)
                }
            }
            NodeView::Guarded { value, conditions } => {
                let new_value = self.substitute_slots(value, arguments)?;
                let (new, changed) = substitute_all(conditions)?;
                if changed || new_value != value {
                    self.guarded(new_value, &new)
                } else {
                    Ok(e)
                }
            }
            _ => Ok(e),
        }
    }
}

/// The arguments `construct` was called with, and their call hash when it
/// was computed (reused when the final arguments are the same).
struct Input<'a> {
    arguments: &'a [Expr],
    hash: Option<u128>,
}

/// A function's identity element: an integer is recognized by its node
/// without interning it.
#[derive(Clone, Copy)]
enum IdentityValue {
    Integer(i64),
    Expr(Expr),
}

fn identity_node(identity: Option<IdentityValue>, e: Expr, node: &Node) -> bool {
    match identity {
        None => false,
        Some(IdentityValue::Expr(value)) => e == value,
        Some(IdentityValue::Integer(value)) => {
            matches!(node, Node::Integer(v) if v.to_i64() == Some(value))
        }
    }
}

/// How many arguments `node` contributes after flattening.
fn nested_len(function: FunctionId, flatten: bool, node: &Node) -> usize {
    match node {
        Node::Call {
            function: inner,
            arguments,
        } if flatten && *inner == function => arguments.len(),
        _ => 1,
    }
}

fn check_arity(descriptor: &FunctionDescriptor, count: usize) -> Result<(), Error> {
    match descriptor.arity {
        Some(arity) if arity as usize != count => Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "arguments".into(),
            },
            format!(
                "'{}' takes {arity} arguments but was given {count}",
                descriptor.name
            ),
        )),
        _ => Ok(()),
    }
}

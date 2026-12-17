use crate::node::Node;
use crate::{
    BuiltinFunction, Commutativity, Construction, ConstructionStep, Ctx, Error, ErrorKind, Expr,
    FactBits, Facts, FunctionDescriptor, FunctionId, FunctionProperties, Identity, NodeView,
    RuleOutcome, RuleTheorem,
};

/// A rule that keeps asking to rebuild is a bug: stop after this many.
const REBUILD_LIMIT: u32 = 64;

impl<'w> Ctx<'w> {
    /// Builds `function(arguments)`: generic canonical form, then the
    /// function's registered rule, then facts and fact slots, then interning,
    /// then guards floated up from the arguments.
    pub fn construct(&self, function: FunctionId, arguments: &[Expr]) -> Result<Expr, Error> {
        let descriptor = self.registered(function)?;
        let properties = descriptor.properties;
        let mut guards = Vec::new();
        let mut arguments = self.strip_guards(arguments, &mut guards)?;
        // Recording only: the input as given, and the theorems rules cite.
        let recording = self.recording();
        let input = recording.then(|| (arguments.clone(), guards.len()));
        let mut cited = Vec::new();
        let identity = match properties.identity {
            Some(identity) if !properties.holds_arguments => Some(self.identity_value(identity)?),
            _ => None,
        };
        let mut rebuilds = 0;
        let result = loop {
            check_arity(descriptor, arguments.len())?;
            if !properties.holds_arguments {
                arguments = self.canonical_arguments(function, &properties, identity, arguments)?;
                if let Some(identity) = identity {
                    match arguments.as_slice() {
                        [] => break identity,
                        [only] => break *only,
                        _ => {}
                    }
                }
            }
            let Some(rule) = descriptor.construct else {
                break self.intern_call(function, descriptor, arguments)?;
            };
            let mut construction = Construction {
                ctx: self,
                function,
                arguments,
                guards: Vec::new(),
                recording,
                cited: Default::default(),
            };
            let outcome = rule(&mut construction)?;
            guards.append(&mut construction.guards);
            if recording {
                cited.append(construction.cited.get_mut());
            }
            match outcome {
                RuleOutcome::Keep => {
                    break self.intern_call(function, descriptor, construction.arguments)?;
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
                    arguments = self.strip_guards(&new, &mut guards)?;
                }
            }
        };
        if let Some((input, floated)) = input
            && !cited.is_empty()
        {
            self.record_construction(|| ConstructionStep {
                function,
                arguments: input,
                output: result,
                conditions: guards[floated..].to_vec(),
                assumed: self.assumed_given(),
                theorems: cited
                    .into_iter()
                    .map(|name| RuleTheorem(std::borrow::Cow::Borrowed(name)))
                    .collect(),
            });
        }
        self.guarded(result, &guards)
    }

    /// Flattens nested calls of an associative function, removes identity
    /// elements, and sorts commuting arguments by [`compare`](Self::compare).
    fn canonical_arguments(
        &self,
        function: FunctionId,
        properties: &FunctionProperties,
        identity: Option<Expr>,
        arguments: Vec<Expr>,
    ) -> Result<Vec<Expr>, Error> {
        let mut flat = Vec::with_capacity(arguments.len());
        for argument in arguments {
            match &self.record_of(argument)?.node {
                Node::Call {
                    function: inner,
                    arguments: nested,
                } if properties.associative && *inner == function => {
                    flat.extend(nested.iter().copied());
                }
                _ => flat.push(argument),
            }
        }
        if let Some(identity) = identity {
            flat.retain(|&argument| argument != identity);
        }
        match properties.commutativity {
            Commutativity::Never => {}
            Commutativity::Always => flat.sort_by(|a, b| self.compare(*a, *b)),
            Commutativity::AmongScalars => {
                // Scalars commute with everything, so they move to the front
                // in canonical order; the others keep their relative order.
                let mut scalars = Vec::with_capacity(flat.len());
                let mut others = Vec::new();
                for argument in flat {
                    if self
                        .record_of(argument)?
                        .facts
                        .bits
                        .contains(FactBits::SCALAR)
                    {
                        scalars.push(argument);
                    } else {
                        others.push(argument);
                    }
                }
                scalars.sort_by(|a, b| self.compare(*a, *b));
                scalars.append(&mut others);
                flat = scalars;
            }
        }
        Ok(flat)
    }

    fn identity_value(&self, identity: Identity) -> Result<Expr, Error> {
        match identity {
            Identity::Integer(value) => self.integer(cedar_arithmetic::Integer::from_i64(value)),
            Identity::Constant(builtin) => self.construct(builtin.id(), &[]),
        }
    }

    fn intern_call(
        &self,
        function: FunctionId,
        descriptor: &'w FunctionDescriptor,
        arguments: Vec<Expr>,
    ) -> Result<Expr, Error> {
        let node = Node::Call {
            function,
            arguments: arguments.into_boxed_slice(),
        };
        self.intern(node, true, |ctx, node| {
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
        })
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

use crate::construction::{Added, Citations, Cited, MAX_ADDED};
use crate::handles::Handles;
use crate::node::Node;
use crate::store::{QUIET, SETTLED, UNSETTLED};
use crate::{
    ArgumentScope, BuiltinFunction, Commutativity, Construction, ConstructionRecord, Ctx,
    Definedness, Error, ErrorKind, Expr, FactBits, Facts, FunctionDescriptor, FunctionId,
    FunctionProperties, GuardRewriteHead, Identity, NodeKind, NodeView, PropertyValue, RuleOutcome,
    StandardDomain, SymbolScope,
};

/// A rule that keeps asking to rebuild is a bug: stop after this many.
const REBUILD_LIMIT: u32 = 64;

/// Capability for the standard scalar Add and Multiply rules. Its caller
/// already established their normal form by reading a polynomial with
/// unique monomials, distinct factors and one nonzero exact coefficient.
#[doc(hidden)]
pub struct CanonicalPolynomialCalls<'a, 'w>(pub(super) &'a Ctx<'w>);

impl CanonicalPolynomialCalls<'_, '_> {
    /// Intern a polynomial sum or product whose arguments are already in
    /// normal form, including canonical order, with no guards or identities.
    /// Two-term sums are excluded: a registered slotted-sum hook can have
    /// additional rules for them.
    pub fn call(&self, builtin: BuiltinFunction, arguments: &[Expr]) -> Result<Expr, Error> {
        let ctx = self.0;
        let function = builtin.id();
        if !matches!(builtin, BuiltinFunction::Add | BuiltinFunction::Multiply)
            || arguments.len()
                < if builtin == BuiltinFunction::Add {
                    3
                } else {
                    2
                }
        {
            return ctx.construct(function, arguments);
        }
        #[cfg(debug_assertions)]
        {
            let ordinary = ctx.construct(function, arguments)?;
            debug_assert!(
                matches!(ctx.view(ordinary)?, NodeView::Call {
                function: f, arguments: a,
            } if f == function && a == arguments),
                "polynomial arguments were not canonical"
            );
        }
        let entry = ctx.registered_entry(function)?;
        let input = Input {
            arguments,
            prefix: entry.call_prefix,
            lookup: None,
        };
        let mut canonical = Handles::with_capacity(arguments.len());
        canonical.extend_from_slice(arguments);
        ctx.intern_call(function, &entry.descriptor, canonical, &input, QUIET)
    }
}

impl<'w> Ctx<'w> {
    /// The standard polynomial builder can use the normal form it has
    /// already established instead of re-running its construction rules.
    /// Custom registries and assumed or recorded calls keep the usual path.
    #[doc(hidden)]
    pub fn canonical_polynomial_calls(&self) -> Option<CanonicalPolynomialCalls<'_, 'w>> {
        if self.assumed.is_some() || self.recording() {
            return None;
        }
        let key = self
            .registry()
            .property_key("canonical_polynomial_arithmetic")?;
        [
            BuiltinFunction::Add,
            BuiltinFunction::Multiply,
            BuiltinFunction::Power,
        ]
        .into_iter()
        .all(|function| {
            matches!(
                self.property(function.id(), key),
                Some(PropertyValue::Flag(true))
            )
        })
        .then_some(CanonicalPolynomialCalls(self))
    }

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
        let entry = self.registered_entry(function)?;
        let descriptor = &entry.descriptor;
        let input = match self.settled(function, entry.call_prefix, arguments)? {
            Lookup::Settled(e) => return Ok(e),
            Lookup::Input(input) => input,
        };
        Ok(self.construct_in_full(function, descriptor, input)?.0)
    }

    /// [`construct`](Self::construct), also returning the result's
    /// [`NodeKind`]. When the result is a call of `function` (as it is
    /// whenever the rule keeps the call) the kind is known without reading
    /// the node, so a binding can choose the class of a new value for free.
    pub fn construct_with_kind(
        &self,
        function: FunctionId,
        arguments: &[Expr],
    ) -> Result<(Expr, NodeKind), Error> {
        let entry = self.registered_entry(function)?;
        let descriptor = &entry.descriptor;
        let input = match self.settled(function, entry.call_prefix, arguments)? {
            Lookup::Settled(e) => return Ok((e, NodeKind::Call(function))),
            Lookup::Input(input) => input,
        };
        match self.construct_in_full(function, descriptor, input)? {
            (e, Some(kind)) => Ok((e, kind)),
            (e, None) => Ok((e, self.node_kind(e)?)),
        }
    }

    /// The settled call `function(arguments)`, if there is one; otherwise
    /// the input with its lookup, for the full construction to reuse.
    #[inline]
    fn settled<'a>(
        &self,
        function: FunctionId,
        prefix: u128,
        arguments: &'a [Expr],
    ) -> Result<Lookup<'a>, Error> {
        let mut input = Input {
            arguments,
            prefix,
            lookup: None,
        };
        if self.assumed.is_none() {
            // While recording, only calls known to cite nothing are skipped:
            // a skipped construction records no step.
            let level = if self.recording() { QUIET } else { SETTLED };
            let hash = self.call_hash_from(prefix, arguments)?;
            let found = self.store().find_call(function, arguments, hash);
            if let Some(index) = found
                && self.store().is_settled(index, level)
            {
                return Ok(Lookup::Settled(self.workspace.handle(index)));
            }
            input.lookup = Some((hash, found));
        }
        Ok(Lookup::Input(input))
    }

    /// The construction itself, after the settled-call lookup, with the
    /// result's kind when it is known without reading the node. Keep the
    /// full construction frame out of the settled-call lookup.
    #[inline(never)]
    fn construct_in_full(
        &self,
        function: FunctionId,
        descriptor: &'w FunctionDescriptor,
        input: Input<'_>,
    ) -> Result<(Expr, Option<NodeKind>), Error> {
        let reuse = input.lookup.is_some();
        let arguments = input.arguments;
        let properties = descriptor.properties;
        let mut guards = Handles::with_capacity(0);
        // An integer identity is recognized by its node, so it is only
        // interned when the result is the identity itself.
        let identity = match properties.identity {
            Some(Identity::Constant(builtin)) if !properties.holds_arguments => {
                Some(IdentityValue::Expr(self.construct(builtin.id(), &[])?))
            }
            Some(Identity::Integer(value)) if !properties.holds_arguments => {
                Some(IdentityValue::Integer(value.into()))
            }
            _ => None,
        };
        let mut run = None;
        let mut arguments = self.gather(
            function,
            &properties,
            identity,
            arguments,
            &mut guards,
            &mut run,
        )?;
        let lifted = guards.len();
        // Recording only: the theorems rules cite.
        let cited_cell: Cited;
        let cited = if self.recording() {
            cited_cell = Cited::default();
            Some(&cited_cell)
        } else {
            None
        };
        let mut rebuilds = 0;
        let (result, kind) = loop {
            check_arity(descriptor, arguments.len())?;
            let mut added = None;
            if !properties.holds_arguments {
                self.order_arguments(&properties, &mut arguments, run, &mut added)?;
                if let Some(identity) = identity {
                    match arguments.as_slice() {
                        [] => break (self.identity_value(identity)?, None),
                        [only] => break (*only, None),
                        _ => {}
                    }
                }
            }
            let Some(rule) = descriptor.construct else {
                let settle = if reuse { QUIET } else { UNSETTLED };
                let e = self.intern_call(function, descriptor, arguments, &input, settle)?;
                break (e, Some(NodeKind::Call(function)));
            };
            let mut construction = Construction {
                ctx: self,
                function,
                arguments,
                guards: Handles::with_capacity(0),
                cited,
                added: added.as_ref(),
            };
            let before = cited.map_or(0, |cited| cited.borrow().theorems.as_slice().len());
            let mut outcome = rule(&mut construction)?;
            if !matches!(outcome, RuleOutcome::Keep | RuleOutcome::ReplaceMatched(_))
                && properties.checks_definedness()
                && self.may_be_undefined(construction.arguments.as_slice())?
            {
                outcome = self.keep_definedness(&mut construction, outcome, before)?;
            }
            // Settled when the rule kept the call and required nothing;
            // quiet when it is also known to have cited nothing (only a
            // recording construction knows).
            let mut settle = UNSETTLED;
            if reuse && construction.guards.is_empty() {
                settle = SETTLED;
            }
            if let Some(cited) = cited
                && settle == SETTLED
                && cited.borrow().theorems.as_slice().len() == before
            {
                settle = QUIET;
            }
            guards.extend_from_slice(construction.guards.as_slice());
            match outcome {
                RuleOutcome::Keep => {
                    let arguments = construction.arguments;
                    let e = self.intern_call(function, descriptor, arguments, &input, settle)?;
                    break (e, Some(NodeKind::Call(function)));
                }
                RuleOutcome::Replace(e) | RuleOutcome::ReplaceMatched(e) => break (e, None),
                RuleOutcome::Canonical(new) => {
                    let settle = match (reuse, cited) {
                        (false, _) => UNSETTLED,
                        (true, None) => SETTLED,
                        (true, Some(_)) => QUIET,
                    };
                    break self
                        .intern_canonical(function, descriptor, identity, &new, &input, settle)?;
                }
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
                    arguments =
                        self.gather(function, &properties, identity, &new, &mut guards, &mut run)?;
                }
            }
        };
        let record = |output| {
            if let Some(cited) = cited {
                let cited = cited.borrow();
                if !cited.theorems.as_slice().is_empty() {
                    self.record_cited(
                        function,
                        input.arguments,
                        output,
                        &cited,
                        properties.keeps_argument_guards,
                    )?;
                }
            }
            Ok::<_, Error>(())
        };
        if guards.is_empty() {
            // A guarded result is already in normal form.
            record(result)?;
            return Ok((result, kind));
        }
        if lifted != 0
            && !properties.holds_arguments
            && let Some(rebuilt) = self.rewrite_guarded_call(
                GuardRewriteHead::Call(function),
                input.arguments,
                &guards.as_slice()[..lifted],
            )?
        {
            record(rebuilt)?;
            return Ok((rebuilt, None));
        }
        let (output, marked) = self.guarded_marked(result, guards.as_slice())?;
        record(output)?;
        Ok((
            output,
            if marked {
                Some(NodeKind::Guarded)
            } else if output == result {
                kind
            } else {
                None
            },
        ))
    }

    /// The step records the actual output. Only input guards may become
    /// premises, and only for a strict head that lifts its argument guards.
    #[cold]
    #[inline(never)]
    fn record_cited(
        &self,
        function: FunctionId,
        given: &[Expr],
        output: Expr,
        cited: &Citations,
        keeps_guards: bool,
    ) -> Result<(), Error> {
        let mut arguments = Handles::with_capacity(given.len());
        let mut conditions = Vec::new();
        for &argument in given {
            arguments.push(match self.view(argument)? {
                NodeView::Guarded {
                    value,
                    conditions: input,
                } if !keeps_guards => {
                    conditions.extend_from_slice(input);
                    value
                }
                _ => argument,
            });
        }
        conditions.sort_unstable_by(|a, b| self.compare(*a, *b));
        conditions.dedup();
        let assumed = self.assumed_given();
        self.record_construction(&ConstructionRecord {
            function,
            arguments: arguments.as_slice(),
            output,
            conditions: &conditions,
            assumed: &assumed,
            theorems: cited.theorems.as_slice(),
        });
        Ok(())
    }

    /// The arguments with guards stripped (their conditions go to `guards`)
    /// and, unless the function holds its arguments, nested calls of an
    /// associative function flattened and identity elements removed. A later
    /// argument of a connective keeps its guards. One allocation, sized for
    /// the result.
    fn gather(
        &self,
        function: FunctionId,
        properties: &FunctionProperties,
        identity: Option<IdentityValue>,
        arguments: &[Expr],
        guards: &mut Handles,
        run: &mut Option<Run>,
    ) -> Result<Handles, Error> {
        *run = None;
        if properties.keeps_argument_guards {
            let mut kept = Handles::with_capacity(arguments.len());
            for &argument in arguments {
                self.record_of(argument)?;
                kept.push(argument);
            }
            return Ok(kept);
        }
        let binds = properties.binds_symbols.is_some()
            || function == BuiltinFunction::ForAll.id()
            || function == BuiltinFunction::Exists.id();
        if binds && let Some(scope) = self.symbol_scope(function, arguments)? {
            return self.gather_bound(arguments, scope, properties.holds_arguments, guards);
        }
        if properties.holds_arguments {
            let mut held = Handles::with_capacity(arguments.len());
            for &argument in arguments {
                held.push(self.strip_guard(argument, guards)?);
            }
            return Ok(held);
        }
        let flatten = properties.associative;
        let mut flat = Handles::with_capacity(arguments.len());
        let mut nested_calls = 0;
        'arguments: for &argument in arguments {
            let mut record = self.record_of(argument)?;
            let mut value = argument;
            loop {
                if let Node::Guarded {
                    value: inner,
                    conditions,
                } = &record.node
                {
                    if !flat.is_empty() && decides_in_order(function) {
                        self.gather_later(function, argument, &mut flat)?;
                        continue 'arguments;
                    }
                    guards.extend_from_slice(conditions);
                    value = *inner;
                } else if record.facts.bits.contains(FactBits::PRESENTATION)
                    && let Node::Call { arguments, .. } = &record.node
                    && let Some(inner) = arguments.first()
                {
                    value = *inner;
                } else {
                    break;
                }
                record = self.record_of(value)?;
            }
            match &record.node {
                Node::Call {
                    function: inner,
                    arguments: nested,
                } if flatten && *inner == function => {
                    // A stored call of this function was gathered when it
                    // was built, so it holds no identity element.
                    nested_calls += 1;
                    *run = Some(Run {
                        call: value,
                        start: flat.len(),
                        len: nested.len(),
                    });
                    flat.extend_from_slice(nested);
                }
                node => {
                    if !identity_node(identity, value, node) {
                        flat.push(value);
                    }
                }
            }
        }
        if nested_calls != 1 {
            *run = None;
        }
        Ok(flat)
    }

    /// Adds a guarded argument of a connective after the first. It may never
    /// be read, so its conditions are none of the whole and stay on it.
    #[cold]
    #[inline(never)]
    fn gather_later(
        &self,
        function: FunctionId,
        argument: Expr,
        flat: &mut Handles,
    ) -> Result<(), Error> {
        let mut own = Handles::with_capacity(0);
        let mut value = argument;
        loop {
            let record = self.record_of(value)?;
            match &record.node {
                Node::Guarded {
                    value: inner,
                    conditions,
                } => {
                    own.extend_from_slice(conditions);
                    value = *inner;
                }
                Node::Call { arguments, .. }
                    if record.facts.bits.contains(FactBits::PRESENTATION)
                        && !arguments.is_empty() =>
                {
                    value = arguments[0];
                }
                // `c ∧ (a ∧ b)` reads `a` first, so a condition of the
                // nested call goes there.
                Node::Call {
                    function: inner,
                    arguments: nested,
                } if *inner == function
                    && function != BuiltinFunction::Implies.id()
                    && !nested.is_empty() =>
                {
                    flat.push(self.guarded(nested[0], own.as_slice())?);
                    flat.extend_from_slice(&nested[1..]);
                    return Ok(());
                }
                _ => {
                    flat.push(self.guarded(value, own.as_slice())?);
                    return Ok(());
                }
            }
        }
    }

    /// The arguments of a call that binds symbols. A condition on a bound
    /// symbol stays on its argument: outside it would be about another
    /// symbol of that name. The other conditions go to `guards`.
    #[cold]
    #[inline(never)]
    fn gather_bound(
        &self,
        arguments: &[Expr],
        scope: SymbolScope<'_>,
        held: bool,
        guards: &mut Handles,
    ) -> Result<Handles, Error> {
        let mut kept = Handles::with_capacity(arguments.len());
        for (index, &argument) in arguments.iter().enumerate() {
            let mut value = argument;
            let mut inside = Vec::new();
            loop {
                let record = self.record_of(value)?;
                match &record.node {
                    Node::Guarded {
                        value: inner,
                        conditions,
                    } => {
                        for &condition in conditions.iter() {
                            if scope.argument(index) != ArgumentScope::Outside
                                && self.mentions_bound(condition, scope)?
                            {
                                inside.push(condition);
                            } else {
                                guards.push(condition);
                            }
                        }
                        value = *inner;
                    }
                    Node::Call { arguments, .. }
                        if !held
                            && record.facts.bits.contains(FactBits::PRESENTATION)
                            && !arguments.is_empty() =>
                    {
                        value = arguments[0];
                    }
                    _ => break,
                }
            }
            kept.push(if inside.is_empty() {
                value
            } else {
                self.guarded(value, &inside)?
            });
        }
        Ok(kept)
    }

    fn mentions_bound(&self, e: Expr, scope: SymbolScope<'_>) -> Result<bool, Error> {
        for &symbol in scope.bound() {
            if self.has_free_symbol(e, symbol)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Sorts commuting arguments by [`compare`](Self::compare), in place.
    /// When `run` is a settled call's arguments and the others were merged
    /// into it, returns their positions (see
    /// [`Construction::added_to_settled`](crate::Construction::added_to_settled)).
    fn order_arguments(
        &self,
        properties: &FunctionProperties,
        arguments: &mut Handles,
        run: Option<Run>,
        added: &mut Option<Added>,
    ) -> Result<(), Error> {
        match properties.commutativity {
            Commutativity::Never => {}
            Commutativity::Always => self.sort_with_run(arguments.as_mut_slice(), run, added),
            Commutativity::AmongScalars => {
                // Scalars commute with everything, so they move to the front
                // in canonical order; the others keep their relative order.
                let mut all_scalar = true;
                let all = arguments.as_slice();
                match run {
                    // A flattened call's arguments may be known to be
                    // scalars: check only the others.
                    Some(run) if self.record_of(run.call)?.scalar_arguments => {
                        for &argument in &all[..run.start] {
                            all_scalar &= self.is_scalar(argument)?;
                        }
                        for &argument in &all[run.start + run.len..] {
                            all_scalar &= self.is_scalar(argument)?;
                        }
                    }
                    _ => {
                        for &argument in all {
                            all_scalar &= self.is_scalar(argument)?;
                        }
                    }
                }
                if all_scalar {
                    self.sort_with_run(arguments.as_mut_slice(), run, added);
                } else {
                    let mut ordered = Handles::with_capacity(arguments.len());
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

    /// Canonical order, when `run` marks the arguments of one flattened
    /// call. Those of a settled call are sorted already (as in `s + t` for a
    /// long sum `s`; those of a [`claim_call`](Self::claim_call) may not
    /// be): the few others are inserted by binary search instead of sorting
    /// all. Equal arguments are the same handle, so the result is the
    /// sort's. Unless assumed facts are in scope, returns where the others
    /// went.
    fn sort_with_run(&self, arguments: &mut [Expr], run: Option<Run>, added: &mut Option<Added>) {
        let Some(Run { call, start, len }) = run else {
            return self.sort(arguments);
        };
        let extra = arguments.len() - len;
        if len < MIN_RUN || extra > MAX_EXTRA || !self.store().is_settled(call.index(), SETTLED) {
            return self.sort(arguments);
        }
        self.insert_into_run(arguments, start, len, added)
    }

    /// `sort_with_run` for a long run and a few others. Out of line, so the
    /// common short construction stays small.
    #[inline(never)]
    fn insert_into_run(
        &self,
        arguments: &mut [Expr],
        start: usize,
        len: usize,
        added: &mut Option<Added>,
    ) {
        let extra = arguments.len() - len;
        let mut others = [Expr(0); MAX_EXTRA];
        others[..start].copy_from_slice(&arguments[..start]);
        others[start..extra].copy_from_slice(&arguments[start + len..]);
        let others = &mut others[..extra];
        self.sort(others);
        arguments.copy_within(start..start + len, 0);
        // The others are sorted, so each goes after the one before: earlier
        // positions never shift.
        let mut positions = Added {
            positions: [0; MAX_ADDED],
            len: extra,
        };
        for (index, &other) in others.iter().enumerate() {
            let filled = len + index;
            let at = arguments[..filled]
                .partition_point(|&e| self.compare(e, other) != std::cmp::Ordering::Greater);
            arguments.copy_within(at..filled, at + 1);
            arguments[at] = other;
            positions.positions[index] = at;
        }
        if self.assumed.is_none() {
            *added = Some(positions);
        }
    }

    /// Whether some value may be undefined where its symbols are not.
    fn may_be_undefined(&self, values: &[Expr]) -> Result<bool, Error> {
        const PARTIAL: u32 = FactBits::HAS_PARTIAL | FactBits::HAS_PENDING;
        for &value in values {
            if self.record_of(value)?.facts.bits.contains(PARTIAL) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// A changed outcome, once the conditions under which the arguments it
    /// drops were defined are required; `Keep`, as if the rule had not
    /// applied, when they cannot be told. Out of line: few arguments may be
    /// undefined.
    #[cold]
    #[inline(never)]
    fn keep_definedness(
        &self,
        construction: &mut Construction<'_, 'w>,
        outcome: RuleOutcome,
        cited_before: usize,
    ) -> Result<RuleOutcome, Error> {
        let Some(keep) = self.registry().keep_definedness else {
            return Ok(outcome);
        };
        let kept = match &outcome {
            RuleOutcome::Keep | RuleOutcome::ReplaceMatched(_) => true,
            RuleOutcome::Replace(e) => keep(construction, std::slice::from_ref(e))?,
            RuleOutcome::Rebuild(new) | RuleOutcome::Canonical(new) => keep(construction, new)?,
        };
        if kept {
            return Ok(outcome);
        }
        construction.guards.truncate(0);
        if let Some(cited) = construction.cited {
            cited.borrow_mut().theorems.truncate(cited_before);
        }
        Ok(RuleOutcome::Keep)
    }

    /// A rule's [`RuleOutcome::Canonical`], as `Rebuild` would end: the
    /// rule runs again on these arguments, keeps them, and requires and
    /// cites nothing. Out of line: rare, and kept out of the loop that
    /// every construction runs.
    #[inline(never)]
    fn intern_canonical(
        &self,
        function: FunctionId,
        descriptor: &'w FunctionDescriptor,
        identity: Option<IdentityValue>,
        new: &[Expr],
        input: &Input<'_>,
        settle: u8,
    ) -> Result<(Expr, Option<NodeKind>), Error> {
        let new = self.canonical_arguments(new);
        check_arity(descriptor, new.len())?;
        if let Some(identity) = identity {
            match new.as_slice() {
                [] => return Ok((self.identity_value(identity)?, None)),
                [only] => return Ok((*only, None)),
                _ => {}
            }
        }
        let e = self.intern_call(function, descriptor, new, input, settle)?;
        Ok((e, Some(NodeKind::Call(function))))
    }

    /// The arguments of a rule's [`RuleOutcome::Canonical`], checked in
    /// debug builds to be in the kernel's canonical form.
    fn canonical_arguments(&self, new: &[Expr]) -> Handles {
        #[cfg(debug_assertions)]
        for pair in new.windows(2) {
            assert_ne!(
                self.compare(pair[0], pair[1]),
                std::cmp::Ordering::Greater,
                "a rule's canonical arguments are not in canonical order"
            );
        }
        #[cfg(debug_assertions)]
        for &argument in new {
            assert!(
                !matches!(self.record_or_panic(argument).node, Node::Guarded { .. }),
                "a rule's canonical arguments hold a guarded value"
            );
        }
        let mut handles = Handles::with_capacity(new.len());
        handles.extend_from_slice(new);
        handles
    }

    fn identity_value(&self, identity: IdentityValue) -> Result<Expr, Error> {
        match identity {
            IdentityValue::Integer(value) => {
                self.integer(verin_arithmetic::Integer::from_i64(value))
            }
            IdentityValue::Expr(e) => Ok(e),
        }
    }

    /// Interns a proof statement or payload container without construction.
    /// In particular, guarded operands must remain operands, not premises.
    /// The call is not marked settled for ordinary expression construction.
    #[doc(hidden)]
    pub fn claim_call(&self, head: BuiltinFunction, arguments: &[Expr]) -> Result<Expr, Error> {
        if !matches!(
            (head, arguments.len()),
            (
                BuiltinFunction::Equal
                    | BuiltinFunction::NotEqual
                    | BuiltinFunction::Less
                    | BuiltinFunction::LessOrEqual
                    | BuiltinFunction::Greater
                    | BuiltinFunction::GreaterOrEqual
                    | BuiltinFunction::Element
                    | BuiltinFunction::Implies,
                2,
            ) | (BuiltinFunction::And | BuiltinFunction::Tuple, _)
                | (BuiltinFunction::ForAll, 2..)
                | (BuiltinFunction::True | BuiltinFunction::False, 0)
        ) {
            return Err(Error::new(
                ErrorKind::Internal,
                "invalid proof statement head or arity",
            ));
        }
        self.check()?;
        let function = head.id();
        let entry = self.registered_entry(function)?;
        let input = Input {
            arguments,
            prefix: entry.call_prefix,
            lookup: None,
        };
        let mut kept = Handles::with_capacity(arguments.len());
        kept.extend_from_slice(arguments);
        self.intern_call(function, &entry.descriptor, kept, &input, UNSETTLED)
    }

    fn intern_call(
        &self,
        function: FunctionId,
        descriptor: &'w FunctionDescriptor,
        arguments: Handles,
        input: &Input<'_>,
        settle: u8,
    ) -> Result<Expr, Error> {
        // Look the call up before building its node: an existing call costs
        // no allocation. The lookup of the input is reused when the
        // arguments did not change.
        let store = self.store();
        let (hash, found) = match input.lookup {
            Some(lookup) if arguments.as_slice() == input.arguments => lookup,
            _ => {
                let hash = self.call_hash_from(input.prefix, arguments.as_slice())?;
                (hash, store.find_call(function, arguments.as_slice(), hash))
            }
        };
        if let Some(index) = found {
            if settle != UNSETTLED {
                store.settle(index, settle);
            }
            return Ok(self.workspace.handle(index));
        }
        let node = Node::Call {
            function,
            arguments: arguments.into_boxed_slice(),
        };
        let e = self.intern_new_call(node, hash, true, |ctx, node| {
            let Node::Call { arguments, .. } = node else {
                unreachable!()
            };
            let mut facts = match descriptor.facts {
                Some(rule) => rule(ctx, function, arguments),
                None => Facts::default(),
            };
            let (contained, scalar_arguments) = ctx.contained_bits_and_scalar(arguments)?;
            facts.bits.0 |= contained;
            if function == BuiltinFunction::Hold.id() {
                facts.bits.0 |= FactBits::HAS_HOLD;
            }
            if match descriptor.properties.definedness {
                Definedness::WithArguments | Definedness::ByFacts => false,
                Definedness::Total => !facts.domain.standard.contains(StandardDomain::COMPLEXES),
                Definedness::Unknown => true,
            } {
                facts.bits.0 |= FactBits::HAS_PARTIAL;
            }
            Ok((facts, scalar_arguments))
        })?;
        if settle != UNSETTLED {
            store.settle(e.index(), settle);
        }
        Ok(e)
    }

    /// Applies a head to arguments. A function value constructs a call; a
    /// lambda substitutes the arguments for its slots; any other head makes
    /// an application node. Guards float up from the head and arguments.
    pub fn apply(&self, head: Expr, arguments: &[Expr]) -> Result<Expr, Error> {
        self.apply_nested(head, arguments, 0)
    }

    /// [`apply`](Self::apply) set off `outer` levels deep inside another
    /// application, or by none where that is 0.
    pub(super) fn apply_nested(
        &self,
        head: Expr,
        arguments: &[Expr],
        outer: u32,
    ) -> Result<Expr, Error> {
        let mut guards = Handles::with_capacity(0);
        let head = self.strip_guard(head, &mut guards)?;
        if let NodeView::Function(function) = self.view(head)? {
            let result = self.construct(function, arguments)?;
            return self.guarded(result, guards.as_slice());
        }
        let given = arguments;
        let arguments = self.strip_guards(given, &mut guards)?;
        let result = match self.view(head)? {
            NodeView::Operator { formula, .. } => {
                self.apply_operator(formula, &arguments, outer)?
            }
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
                let result = self.instantiate_nested(body, &arguments, outer)?;
                if self.may_be_undefined(&arguments)? {
                    self.require_ignored(body, &arguments, result, &mut guards)?;
                }
                result
            }
            _ => {
                if guards.is_empty() {
                    return self.intern_application(head, arguments);
                }
                if let Some(rebuilt) = self.rewrite_guarded_call(
                    GuardRewriteHead::Apply(head),
                    given,
                    guards.as_slice(),
                )? {
                    return Ok(rebuilt);
                }
                self.intern_application(head, arguments)?
            }
        };
        self.guarded(result, guards.as_slice())
    }

    /// Requires, for the arguments a lambda with this `body` ignores, the
    /// conditions under which they are defined: an application is undefined
    /// where an argument is, so `(z ↦ 0)(1/y)` is 0 where `y ≠ 0`. An
    /// argument whose conditions cannot be told is required to equal itself.
    #[cold]
    #[inline(never)]
    fn require_ignored(
        &self,
        body: Expr,
        arguments: &[Expr],
        result: Expr,
        guards: &mut Handles,
    ) -> Result<(), Error> {
        let Some(keep) = self.registry().keep_definedness else {
            return Ok(());
        };
        for (position, &argument) in arguments.iter().enumerate() {
            if !self.may_be_undefined(&[argument])?
                || self.has_free_slot(body, 0, &|slot| slot as usize == position)?
            {
                continue;
            }
            let mut ignored = Handles::with_capacity(1);
            ignored.push(argument);
            let mut construction = Construction {
                ctx: self,
                function: BuiltinFunction::Tuple.id(),
                arguments: ignored,
                guards: Handles::with_capacity(0),
                cited: None,
                added: None,
            };
            if keep(&mut construction, &[result])? {
                guards.extend_from_slice(construction.guards.as_slice());
            } else {
                guards.push(self.claim_call(BuiltinFunction::Equal, &[argument, argument])?);
            }
        }
        Ok(())
    }

    #[inline]
    fn intern_application(&self, head: Expr, arguments: Vec<Expr>) -> Result<Expr, Error> {
        let node = Node::Apply {
            head,
            arguments: arguments.into_boxed_slice(),
        };
        self.intern(node, true, |ctx, node| {
            let Node::Apply { head, arguments } = node else {
                unreachable!()
            };
            let mut facts = match ctx.registry().application_facts_hook() {
                Some(hook) => hook(ctx, *head, arguments)?,
                None => Facts::default(),
            };
            facts.bits.0 |= ctx.contained_bits(node.children())?;
            // A declared function is total, as `f : ℂ → ℂ` in Lean.
            if !facts.domain.standard.contains(StandardDomain::COMPLEXES) {
                facts.bits.0 |= FactBits::HAS_PARTIAL;
            }
            Ok(facts)
        })
    }
}

/// Where the arguments of a flattened call sit among the gathered ones.
#[derive(Clone, Copy)]
struct Run {
    /// The flattened call.
    call: Expr,
    start: usize,
    len: usize,
}

/// `sort_with_run` inserts at most this many arguments into a run of at
/// least `MIN_RUN`; otherwise sorting is as cheap.
const MAX_EXTRA: usize = MAX_ADDED;
const MIN_RUN: usize = 8;

/// A settled call, or the input of a construction to run in full.
enum Lookup<'a> {
    Settled(Expr),
    Input(Input<'a>),
}

/// The arguments `construct` was called with, and, when they were looked
/// up, their call hash and the stored call found (reused when the final
/// arguments are the same).
struct Input<'a> {
    arguments: &'a [Expr],
    /// The function's call-hash prefix.
    prefix: u128,
    lookup: Option<(u128, Option<u32>)>,
}

/// A function's identity element: an integer is recognized by its node
/// without interning it.
#[derive(Clone, Copy)]
enum IdentityValue {
    Integer(i64),
    Expr(Expr),
}

/// Whether the function reads its arguments from the left and stops at one
/// that decides the value, as `∧`, `∨`, and `⇒` do.
fn decides_in_order(function: FunctionId) -> bool {
    [
        BuiltinFunction::And,
        BuiltinFunction::Or,
        BuiltinFunction::Implies,
    ]
    .iter()
    .any(|connective| connective.id() == function)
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

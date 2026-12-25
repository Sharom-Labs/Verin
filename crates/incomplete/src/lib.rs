//! Shared inert invocation format. Parsing and printing do not dispatch a
//! stopped call, and neither its name nor its text options are math symbols.

use verin_kernel::{
    Ctx, Decorations, Error, ErrorKind, Expr, FactBits, FunctionDescriptor, FunctionId,
    FunctionProperties, IncompleteLimit, Integer, NodeView, PropertyValue, RegistrationError,
    RegistryBuilder,
};

mod values;
pub use values::{read_resume, resume_payload, simplify};

const CALL: &str = "uncomputed";
const TEXT: &str = "verin.internal.incomplete_text";
const RESUME_VIEW: &str = "verin.internal.incomplete_resume_view";
const PENDING_INPUTS: &str = "incomplete.pending_inputs";

/// Save the inert invocation arguments that a deferred operation wants to
/// show (and allow retrying) if its budget expires before evaluation.
pub fn save_pending_inputs(
    ctx: &Ctx<'_>,
    facts: &mut verin_kernel::Facts,
    inputs: &[Expr],
) -> Result<(), Error> {
    if let Some(slot) = ctx.fact_slot(PENDING_INPUTS) {
        let packed = ctx.construct(head(ctx, CALL)?, inputs)?;
        facts
            .slots
            .push((slot, verin_kernel::FactValue(packed.to_bits())));
    }
    Ok(())
}

pub fn pending_inputs<'w>(ctx: &Ctx<'w>, pending: Expr) -> Result<Option<&'w [Expr]>, Error> {
    let Some(slot) = ctx.fact_slot(PENDING_INPUTS) else {
        return Ok(None);
    };
    let facts = ctx.facts(pending)?;
    let Some((_, value)) = facts.slots.iter().find(|(id, _)| *id == slot) else {
        return Ok(None);
    };
    let NodeView::Call { arguments, .. } = ctx.view(Expr::from_bits(value.0))? else {
        return Ok(None);
    };
    Ok(Some(arguments))
}

#[derive(Clone, Copy)]
pub enum Reason {
    Time,
    Memory,
    Branches,
    Interrupted,
}

impl Reason {
    const ALL: [Self; 4] = [Self::Time, Self::Memory, Self::Branches, Self::Interrupted];

    pub const fn key(self) -> &'static str {
        match self {
            Self::Time => "time_limit",
            Self::Memory => "memory_limit",
            Self::Branches => "branch_limit",
            Self::Interrupted => "interrupted",
        }
    }

    pub const fn label(self) -> &'static str {
        match self {
            Self::Time => "time limit",
            Self::Memory => "memory limit",
            Self::Branches => "branch limit",
            Self::Interrupted => "interrupted",
        }
    }

    pub const fn hint(self) -> &'static str {
        match self {
            Self::Time => "Try the call again with a larger time budget or scope time limit.",
            Self::Memory => "Try the call again with a larger memory budget or scope memory limit.",
            Self::Branches => "Try again with a larger maximum_branches.",
            Self::Interrupted => "Try the call again when it can run to completion.",
        }
    }

    pub fn from_error(error: &Error) -> Option<Self> {
        use verin_execution::InterruptKind;
        Some(match error.kind.interruption()?.kind {
            InterruptKind::TimeLimit { .. } => Self::Time,
            InterruptKind::MemoryLimit { .. } | InterruptKind::EngineMemoryLimit { .. } => {
                Self::Memory
            }
            InterruptKind::StackLimit | InterruptKind::Cancelled => return None,
        })
    }

    pub fn from_label(label: &str) -> Result<Self, Error> {
        if let Some(reason) = Self::ALL.into_iter().find(|reason| reason.label() == label) {
            return Ok(reason);
        }
        // Only three choices; order suggestions by character edit distance.
        let nearest = Self::ALL
            .into_iter()
            .min_by_key(|reason| distance(label, reason.label()));
        let suggestions: Vec<String> = nearest
            .into_iter()
            .map(|reason| reason.label().into())
            .collect();
        Err(Error::new(
            ErrorKind::UnknownName {
                name: label.into(),
                suggestions: suggestions.clone(),
            },
            format!(
                "unknown incomplete reason {label:?}; did you mean {:?}?",
                suggestions[0]
            ),
        ))
    }

    #[doc(hidden)]
    pub fn from_key(key: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|reason| reason.key() == key)
    }
}

fn distance(input: &str, choice: &str) -> usize {
    let mut row: Vec<_> = (0..=choice.len()).collect();
    for (index, c) in input.chars().enumerate() {
        let mut previous = row[0];
        row[0] = index + 1;
        for (j, b) in choice.chars().enumerate() {
            let next = (previous + usize::from(c != b))
                .min(row[j] + 1)
                .min(row[j + 1] + 1);
            previous = std::mem::replace(&mut row[j + 1], next);
        }
    }
    row[choice.len()]
}

pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.fact_slot(verin_kernel::FactSlotDescriptor {
        name: PENDING_INPUTS.into(),
        hook: |_, _| Ok(None),
    })?;
    let key = builder.property_key("unevaluated_operation");
    for reason in Reason::ALL {
        let head = register_head(builder, reason.key(), Some(1))?;
        builder.function_property(head, key, PropertyValue::Text(reason.key().into()))?;
    }
    register_head(builder, CALL, None)?;
    register_head(builder, TEXT, Some(1))?;
    // Nest a presentation-only view inside the ordinary best-result
    // wrapper. The kernel already projects the first argument of such a
    // view for mathematics; only the diagnostic printer opens the payload.
    builder.function(FunctionDescriptor {
        name: RESUME_VIEW.into(),
        decorations: Decorations::default(),
        arity: Some(2),
        properties: FunctionProperties {
            holds_arguments: true,
            keeps_argument_guards: true,
            ..FunctionProperties::default()
        },
        construct: None,
        facts: Some(|ctx, _, args| {
            let mut facts = ctx.stored_facts(args[0]).expect("checked argument").clone();
            facts.bits.0 |= FactBits::PRESENTATION;
            facts
        }),
    })?;
    Ok(())
}

fn register_head(
    builder: &mut RegistryBuilder,
    name: &str,
    arity: Option<u32>,
) -> Result<FunctionId, RegistrationError> {
    builder.function(FunctionDescriptor {
        name: name.into(),
        decorations: Decorations::default(),
        arity,
        properties: FunctionProperties {
            holds_arguments: true,
            keeps_argument_guards: true,
            ..FunctionProperties::default()
        },
        construct: None,
        facts: None,
    })
}

fn head(ctx: &Ctx<'_>, name: &str) -> Result<FunctionId, Error> {
    ctx.registry().function(name).ok_or_else(|| {
        Error::new(
            ErrorKind::Internal,
            format!("missing incomplete-result head {name}"),
        )
    })
}

pub fn build(ctx: &Ctx<'_>, reason: Reason, name: &str, inputs: &[Expr]) -> Result<Expr, Error> {
    if let [best, rest @ ..] = inputs
        && rest.len() <= 1
        && (rest.is_empty() || values::is_payload(ctx, rest[0])?)
    {
        let limit = match reason {
            Reason::Time => Some(IncompleteLimit::Time),
            Reason::Memory => Some(IncompleteLimit::Memory),
            Reason::Branches => Some(IncompleteLimit::Branches),
            Reason::Interrupted => None,
        };
        if let Some(limit) = limit
            && ctx
                .registry()
                .function(&format!(
                    "best_{}_{}",
                    name.replace('_', "__").replace('.', "_"),
                    reason.key()
                ))
                .is_some()
        {
            let best = match rest {
                [payload] => ctx.construct(head(ctx, RESUME_VIEW)?, &[*best, *payload])?,
                _ => *best,
            };
            return ctx.incomplete_best(name, best, limit);
        }
    }
    let inputs = if name == "integrate"
        && let [short @ .., over] = inputs
        && short.len() == 3
        && matches!(ctx.view(*over)?, NodeView::Call { function, arguments: [] } if function == verin_kernel::BuiltinFunction::Tuple.id())
    {
        short
    } else {
        inputs
    };
    let call = call(ctx, name, inputs)?;
    ctx.construct(head(ctx, reason.key())?, &[call])
}

fn call(ctx: &Ctx<'_>, name: &str, inputs: &[Expr]) -> Result<Expr, Error> {
    let mut arguments = Vec::with_capacity(inputs.len() + 1);
    arguments.push(text(ctx, name)?);
    arguments.extend_from_slice(inputs);
    ctx.construct(head(ctx, CALL)?, &arguments)
}

/// Text within a diagnostic is not a free symbol or a mathematical integer.
pub fn text(ctx: &Ctx<'_>, text: &str) -> Result<Expr, Error> {
    let mut bytes: Vec<_> = text.bytes().chain([1]).collect();
    bytes.resize(bytes.len().next_multiple_of(8), 0);
    let limbs = bytes
        .as_chunks::<8>()
        .0
        .iter()
        .copied()
        .map(u64::from_le_bytes)
        .collect();
    let number = ctx.integer(Integer::from_sign_and_limbs(false, limbs))?;
    ctx.construct(head(ctx, TEXT)?, &[number])
}

pub fn read_text(ctx: &Ctx<'_>, e: Expr) -> Result<Option<String>, Error> {
    let NodeView::Call {
        function,
        arguments: [number],
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    if !ctx
        .registry()
        .function_descriptor(function)
        .is_some_and(|head| head.name == TEXT)
    {
        return Ok(None);
    }
    unpack_text(ctx, *number)
}

fn unpack_text(ctx: &Ctx<'_>, e: Expr) -> Result<Option<String>, Error> {
    let NodeView::Integer(number) = ctx.view(e)? else {
        return Ok(None);
    };
    if number.is_negative() {
        return Ok(None);
    }
    let mut bytes: Vec<_> = number
        .magnitude_limbs()
        .iter()
        .flat_map(|limb| limb.to_le_bytes())
        .collect();
    while bytes.last() == Some(&0) {
        bytes.pop();
    }
    if bytes.pop() != Some(1) {
        return Ok(None);
    }
    Ok(String::from_utf8(bytes).ok())
}

pub struct Invocation<'w> {
    pub reason: Reason,
    pub name: String,
    pub inputs: &'w [Expr],
    /// Saved expressions from before the text carrier used an integer for a
    /// named option on integrate. Decode that legacy input for display.
    pub legacy: bool,
}

impl Invocation<'_> {
    pub fn display_name(&self) -> &str {
        if self.name == "integrate" {
            "integral"
        } else {
            &self.name
        }
    }

    pub fn display_inputs(&self, ctx: &Ctx<'_>, reconstruct: bool) -> Result<Vec<usize>, Error> {
        let mut indices: Vec<usize> = (0..self.inputs.len()).collect();
        if !reconstruct && self.resume_payload(ctx)?.is_some() {
            indices.pop();
        }
        if self.name == "integrate" && self.resume_payload(ctx)?.is_none() && indices.len() >= 3 {
            if let [_, _, _, over] = self.inputs
                && matches!(ctx.view(*over)?, NodeView::Call { function, arguments: [] } if function == verin_kernel::BuiltinFunction::Tuple.id())
            {
                indices.pop();
            }
            if self.input_text(ctx, 2)?.as_deref() == Some("auto") {
                indices.remove(2);
            }
        }
        Ok(indices)
    }

    /// Distinguish a missing payload (legacy marker) from a payload whose
    /// arguments cannot be replayed (for example an opaque host callback).
    pub fn resume_payload(&self, ctx: &Ctx<'_>) -> Result<Option<Expr>, Error> {
        if let Some(&last) = self.inputs.last()
            && values::is_payload(ctx, last)?
        {
            return Ok(Some(last));
        }
        Ok(None)
    }

    pub fn input_text(&self, ctx: &Ctx<'_>, index: usize) -> Result<Option<String>, Error> {
        let argument = self.inputs[index];
        if self.legacy && self.name == "integrate" && index == 2 {
            return unpack_text(ctx, argument);
        }
        read_text(ctx, argument)
    }
}

pub fn view<'w>(
    ctx: &Ctx<'w>,
    e: Expr,
    function: FunctionId,
    arguments: &'w [Expr],
) -> Result<Option<Invocation<'w>>, Error> {
    let registry = ctx.registry();
    let Some(descriptor) = registry.function_descriptor(function) else {
        return Ok(None);
    };
    if let Some(reason) = Reason::from_key(&descriptor.name) {
        let [call] = arguments else { return Ok(None) };
        let NodeView::Call {
            function,
            arguments: [name, inputs @ ..],
        } = ctx.view(*call)?
        else {
            return Ok(None);
        };
        if Some(function) != registry.function(CALL) {
            return Ok(None);
        }
        if let Some(name) = read_text(ctx, *name)? {
            return Ok(Some(Invocation {
                reason,
                name,
                inputs,
                legacy: false,
            }));
        }
        if let NodeView::Symbol(symbol) = ctx.view(*name)?
            && let Some(encoded) = ctx
                .symbol_definition(symbol)?
                .name
                .strip_prefix("uncomputed_")
        {
            return Ok(Some(Invocation {
                reason,
                name: decode_name(encoded),
                inputs,
                legacy: true,
            }));
        }
        return Ok(None);
    }
    if let Some(stem) = descriptor.name.strip_prefix("best_")
        && let Some(best) = ctx.incomplete_best_info(e)?
        && let Some(reason) = Reason::from_key(best.reason)
        && let Some(encoded) = stem
            .strip_suffix(reason.key())
            .and_then(|s| s.strip_suffix('_'))
    {
        let inputs = match ctx.view(best.value)? {
            NodeView::Call {
                function,
                arguments,
            } if Some(function) == registry.function(RESUME_VIEW) => arguments,
            _ => arguments,
        };
        return Ok(Some(Invocation {
            reason,
            name: decode_name(encoded),
            inputs,
            legacy: false,
        }));
    }
    Ok(None)
}

fn decode_name(encoded: &str) -> String {
    let mut chars = encoded.chars().peekable();
    let mut name = String::with_capacity(encoded.len());
    while let Some(c) = chars.next() {
        name.push(if c != '_' {
            c
        } else if chars.next_if_eq(&'_').is_some() {
            '_'
        } else {
            '.'
        });
    }
    name
}

/// Assemble an already-earned partial answer after a resource stop. The
/// short finalization deadline is only for packaging saved handles; it is
/// never used to search for more answers. If packaging itself cannot finish,
/// leave the original interruption intact. Hard memory stops get no extra
/// allocation allowance here.
pub fn publish_partial(
    ctx: &Ctx<'_>,
    error: Error,
    finish: impl FnOnce(&Ctx<'_>, Reason) -> Result<(Expr, Expr), Error>,
) -> Error {
    publish_parts(ctx, error, |ctx, reason| {
        finish(ctx, reason).map(|(value, part)| (value, vec![part]))
    })
}

/// Publish several independent stopped parts of an exact partial result.
pub fn publish_parts(
    ctx: &Ctx<'_>,
    error: Error,
    finish: impl FnOnce(&Ctx<'_>, Reason) -> Result<(Expr, Vec<Expr>), Error>,
) -> Error {
    let Some(reason @ Reason::Time) = Reason::from_error(&error) else {
        return error;
    };
    if ctx.registry().function(CALL).is_none() {
        return error;
    }
    let limits = verin_execution::Limits {
        time_limit: Some(std::time::Duration::from_millis(1)),
        ..*ctx.run().limits()
    };
    let run = verin_execution::Run::new(
        limits,
        verin_execution::Clock::system(),
        verin_execution::CancelToken::new(),
        ctx.run().engine_memory().clone(),
        1,
    );
    match ctx
        .workspace()
        .run(ctx.settings().clone(), &run, |ctx| finish(ctx, reason))
    {
        Ok((expression, parts)) if !parts.is_empty() => Error::new(
            ErrorKind::Incomplete {
                expression,
                parts: parts
                    .into_iter()
                    .map(|part| verin_kernel::IncompletePart {
                        part,
                        reason: reason.key().into(),
                        hint: reason.hint().into(),
                    })
                    .collect(),
            },
            error.message,
        ),
        _ => error,
    }
}

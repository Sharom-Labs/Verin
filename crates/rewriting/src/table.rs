//! Pure finite lookup functions. A lambda carries its exact, ordered table
//! as held data, so it uses ordinary application, storage and translation.
use verin_kernel::{
    BuiltinFunction as F, Construction, Ctx, Decorations, Error, ErrorKind, Expr,
    FunctionDescriptor, FunctionProperties, NodeView, RegistrationError, RegistryBuilder,
    RuleOutcome, Value,
};

const DATA: &str = "function_table";
const LOOKUP: &str = "function_table_lookup";
pub(super) const OPERATION: &str = "function.from_table";

pub(super) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.function(FunctionDescriptor {
        name: DATA.into(),
        decorations: Decorations::default(),
        arity: None,
        properties: FunctionProperties {
            holds_arguments: true,
            keeps_argument_guards: true,
            ..FunctionProperties::default()
        },
        construct: Some(canonical_table),
        facts: None,
    })?;
    builder.function(FunctionDescriptor {
        name: LOOKUP.into(),
        decorations: Decorations::default(),
        arity: None,
        properties: FunctionProperties::default(),
        construct: Some(lookup),
        facts: None,
    })?;
    builder.operation(OPERATION, from_values)
}

fn invalid(message: &str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "table".into(),
        },
        message,
    )
}

fn from_values(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [Value::List(rows)] = args else {
        return Err(invalid(
            "use a nonempty mapping of argument tuples to values",
        ));
    };
    let mut pairs = Vec::with_capacity(rows.len());
    let mut arity = None;
    for row in rows {
        ctx.check()?;
        let Value::List(pair) = row else {
            return Err(invalid("each row needs an argument tuple and its value"));
        };
        let [Value::List(key), Value::Expr(value)] = pair.as_slice() else {
            return Err(invalid(
                "use tuple keys and expression values, such as {(1, 2): 3}",
            ));
        };
        if arity
            .replace(key.len())
            .is_some_and(|previous| previous != key.len())
        {
            return Err(invalid("every key must have the same tuple arity"));
        }
        let mut tuple = Vec::with_capacity(key.len());
        for member in key {
            let Value::Expr(member) = member else {
                return Err(invalid("tuple members must be exact expressions"));
            };
            let member = ctx.force(*member)?;
            if matches!(ctx.view(member)?, NodeView::Guarded { .. }) {
                return Err(invalid(
                    "table keys are exact values and cannot carry guards",
                ));
            }
            tuple.push(member);
        }
        pairs.push((ctx.construct_builtin(F::Tuple, &tuple)?, *value));
    }
    let arity = arity.ok_or_else(|| invalid("a nonempty table is needed to infer the arity"))?;
    let arity = u32::try_from(arity).map_err(|_| invalid("table arity does not fit a function"))?;
    let lookup = ctx.registry().function(LOOKUP).expect("declared lookup");
    let table = ctx.registry().function(DATA).expect("declared table");
    let cells: Vec<_> = pairs
        .into_iter()
        .flat_map(|(key, value)| [key, value])
        .collect();
    // The closed binder prevents slot substitution traversing immutable
    // table data on each application.
    let data = ctx.lambda(0, ctx.construct(table, &cells)?)?;
    let mut arguments = vec![data];
    for i in 0..arity {
        arguments.push(ctx.slot(i)?);
    }
    let body = ctx.construct(lookup, &arguments)?;
    Ok(Value::Expr(ctx.lambda(arity, body)?))
}

fn canonical_table(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let (rows, rest) = c.arguments().as_chunks::<2>();
    if rows.is_empty() || !rest.is_empty() {
        return Err(invalid("the lookup table must contain key-value pairs"));
    }
    let mut previous = None;
    let mut sorted = true;
    let mut arity = None;
    for &[key, _] in rows {
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(key)?
        else {
            return Err(invalid("use exact tuple keys"));
        };
        if function != F::Tuple.id()
            || arity
                .replace(arguments.len())
                .is_some_and(|old| old != arguments.len())
        {
            return Err(invalid("every key must have the same tuple arity"));
        }
        if let Some(p) = previous {
            sorted &= ctx.compare(p, key).is_lt();
        }
        previous = Some(key);
    }
    if sorted {
        return Ok(RuleOutcome::Keep);
    }
    let mut ordered = rows.to_vec();
    ordered.sort_unstable_by(|a, b| ctx.compare(a[0], b[0]));
    if ordered.windows(2).any(|rows| rows[0][0] == rows[1][0]) {
        return Err(invalid("each exact argument tuple may appear only once"));
    }
    Ok(RuleOutcome::Rebuild(
        ordered.into_iter().flatten().collect(),
    ))
}

fn lookup(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let [data, arguments @ ..] = c.arguments() else {
        return Err(invalid("missing lookup table"));
    };
    let rows = table_rows(ctx, *data)?.ok_or_else(|| invalid("expected lookup table data"))?;
    // The same body serves as both the function definition and as exact,
    // unevaluated syntax for a miss. No candidate is evaluated or sampled.
    if arguments
        .iter()
        .any(|&e| matches!(ctx.view(e), Ok(NodeView::Slot(_))))
    {
        return Ok(RuleOutcome::Keep);
    }
    let key = ctx.construct_builtin(F::Tuple, arguments)?;
    Ok(rows
        .binary_search_by(|row| ctx.compare(row[0], key))
        .map_or(RuleOutcome::Keep, |index| {
            RuleOutcome::Replace(rows[index][1])
        }))
}

fn table_rows<'w>(ctx: &Ctx<'w>, data: Expr) -> Result<Option<&'w [[Expr; 2]]>, Error> {
    let NodeView::Lambda { arity: 0, body } = ctx.view(data)? else {
        return Ok(None);
    };
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(body)?
    else {
        return Ok(None);
    };
    let (rows, rest) = arguments.as_chunks::<2>();
    Ok(
        (ctx.registry().function(DATA) == Some(function) && !rows.is_empty() && rest.is_empty())
            .then_some(rows),
    )
}

/// Read the stored entries of a lookup definition or a call that missed.
#[doc(hidden)]
pub fn table_parts<'w>(ctx: &Ctx<'w>, e: Expr) -> Result<Option<TableParts<'w>>, Error> {
    let (body, definition) = match ctx.view(e)? {
        NodeView::Lambda { body, .. } => (body, true),
        _ => (e, false),
    };
    let NodeView::Call {
        function,
        arguments: [data, arguments @ ..],
    } = ctx.view(body)?
    else {
        return Ok(None);
    };
    if ctx.registry().function(LOOKUP) != Some(function) {
        return Ok(None);
    }
    if definition && !arguments.iter().enumerate().all(|(index, &argument)| {
        matches!(ctx.view(argument), Ok(NodeView::Slot(slot)) if slot as usize == index)
    }) {
        return Ok(None);
    }
    Ok(table_rows(ctx, *data)?.map(|rows| TableParts {
        rows,
        arguments: (!definition).then_some(arguments),
    }))
}

#[doc(hidden)]
pub struct TableParts<'w> {
    pub rows: &'w [[Expr; 2]],
    pub arguments: Option<&'w [Expr]>,
}

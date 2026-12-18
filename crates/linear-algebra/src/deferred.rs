//! Preflight checks and structural matrix operations. Pending metadata is
//! local to the workspace: each slot names the operand, never an answer.
use crate::{
    matrix::{self, read_dense, split_guards, with_guards},
    operations::{self, expression, invalid, inverse::singular},
    symbolic::{integer, is_zero},
};
use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, FactBits, FactSlotDescriptor, FactValue,
    Facts, FunctionDescriptor, FunctionId, NodeView, PendingSpec, PropertyValue, RegistrationError,
    RegistryBuilder, Shape, Value,
};

mod comparison;
const DET: &str = "matrix.determinant";
const INVERSE: &str = "matrix.inverse";
const POWER: &str = "matrix.power";
const EXP: &str = "matrix.exp";
const INDEX: &str = "matrix.exponent";

pub(super) fn register(
    b: &mut RegistryBuilder,
    matrix: FunctionId,
) -> Result<(), RegistrationError> {
    let key = b.property_key("determinant_comparison");
    b.function_property(matrix, key, PropertyValue::Native(comparison::decision))?;
    for name in [INVERSE, EXP, POWER, INDEX, DET] {
        b.fact_slot(FactSlotDescriptor {
            name: name.into(),
            hook: |_, _| Ok(None),
        })?;
    }
    for name in [
        "inverse",
        "determinant",
        "matrix_power",
        "exp",
        "cofactor_matrix",
        "adjugate",
    ] {
        let key = b.property_key(name);
        let hook = match name {
            "inverse" => PropertyValue::Native(|c, a| pending(c, "inverse", a)),
            "determinant" => PropertyValue::Native(|c, a| pending(c, "determinant", a)),
            "matrix_power" => PropertyValue::Native(|c, a| pending(c, "matrix_power", a)),
            "exp" => PropertyValue::Native(|c, a| pending(c, "exp", a)),
            "adjugate" => PropertyValue::Native(|c, a| pending(c, "adjugate", a)),
            _ => PropertyValue::Native(|c, a| pending(c, "cofactor_matrix", a)),
        };
        b.function_property(matrix, key, hook)?;
    }
    for (name, arity) in [
        ("matrix_add", 2),
        ("matrix_multiply", 2),
        ("matrix_power", 2),
        ("linear_solve", 2),
        ("matrix_exp", 1),
        ("trace", 1),
        ("determinant", 1),
        ("inverse", 1),
        ("transpose", 1),
        ("entry", 3),
    ] {
        b.function(FunctionDescriptor {
            name: name.into(),
            arity: Some(arity),
            decorations: Default::default(),
            properties: Default::default(),
            construct: None,
            facts: Some(symbolic_facts),
        })?;
    }
    Ok(())
}
fn shape(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Shape>, Error> {
    Ok(ctx.facts(e)?.domain.shape.clone())
}
fn mismatch() -> Error {
    Error::new(
        ErrorKind::ShapeMismatch,
        "use a square matrix for this operation, or compatible shapes for a matrix sum or product",
    )
}
fn square(ctx: &Ctx<'_>, e: Expr) -> Result<Shape, Error> {
    let Some(s) = shape(ctx, e)? else {
        return Err(invalid("matrix", "expected a matrix or a matrix symbol"));
    };
    if s.0.len() != 2 || s.0[0] != s.0[1] {
        return Err(mismatch());
    }
    Ok(s)
}
// Intersect upward-closed entry domains, dropping refinements that do not
// survive the operation. An inverse over inferred integer entries can have
// rational entries. A determinant need not preserve nonnegativity.
fn entries(ctx: &Ctx<'_>, name: &str, args: &[Expr]) -> verin_kernel::StandardDomain {
    use verin_kernel::StandardDomain as D;
    let Some(&a) = args.first() else { return D(0) };
    let Ok(facts) = ctx.facts(a) else { return D(0) };
    let mut d = facts.domain.standard.0;
    if matches!(name, "matrix_add" | "matrix_multiply" | "linear_solve")
        && let Some(&b) = args.get(1)
    {
        let Ok(other) = ctx.facts(b) else { return D(0) };
        d &= other.domain.standard.0;
    }
    if !matches!(name, "entry" | "transpose") {
        d &= !D::NATURALS;
    }
    if matches!(
        name,
        "inverse" | "linear_solve" | "matrix_power" | "matrix_exp" | "exp"
    ) {
        d &= !D::INTEGERS;
    }
    if matches!(name, "matrix_exp" | "exp") {
        d &= !D::RATIONALS;
    }
    D(d)
}
fn symbolic_facts(ctx: &Ctx<'_>, f: FunctionId, args: &[Expr]) -> Facts {
    let mut facts = Facts::default();
    let Some(desc) = ctx.registry().function_descriptor(f) else {
        return facts;
    };
    let name = desc.name.as_str();
    facts.domain.standard = entries(ctx, name, args);
    if matches!(name, "entry" | "trace" | "determinant") {
        facts.bits = FactBits(FactBits::SCALAR);
        return facts;
    }
    let mut s = shape(ctx, args[0]).ok().flatten();
    if name == "matrix_multiply"
        && let Ok(Some(b)) = shape(ctx, args[1])
    {
        if let Some(a) = &mut s {
            if let ([_, n], [_, m]) = (a.0.as_mut_slice(), b.0.as_slice()) {
                *n = *m
            }
        } else {
            s = Some(b)
        }
    }
    if name == "linear_solve" {
        s = shape(ctx, args[1]).ok().flatten()
    }
    if name == "transpose"
        && let Some(a) = &mut s
    {
        a.0.reverse()
    }
    facts.domain.shape = s;
    facts
}
fn put(ctx: &Ctx<'_>, facts: &mut Facts, slot: &str, v: Expr) {
    if let Some(id) = ctx.fact_slot(slot) {
        facts.slots.push((id, FactValue(v.to_bits())))
    }
}
fn get(ctx: &Ctx<'_>, e: Expr, slot: &str) -> Result<Option<Expr>, Error> {
    if !matches!(ctx.view(e)?, NodeView::Pending(_)) {
        return Ok(None);
    }
    let id = ctx.fact_slot(slot);
    Ok(ctx
        .facts(e)?
        .slots
        .iter()
        .find(|(k, _)| Some(*k) == id)
        .map(|(_, v)| Expr::from_bits(v.0)))
}
// The constructor already checked row lengths. Borrow the rows directly:
// allocating a Dense here duplicates the work done when forcing the inverse.
fn small_singular(ctx: &Ctx<'_>, a: Expr) -> Result<bool, Error> {
    let NodeView::Call {
        arguments: rows, ..
    } = ctx.view(a)?
    else {
        return Ok(false);
    };
    match rows {
        [r] => match matrix::row_entries(ctx, *r)? {
            Some([x]) => is_zero(ctx, *x),
            _ => Ok(false),
        },
        [r, s] => {
            let (Some([a, b]), Some([c, d])) =
                (matrix::row_entries(ctx, *r)?, matrix::row_entries(ctx, *s)?)
            else {
                return Ok(false);
            };
            // Each product of two signed 64-bit entries fits in i128.
            let small = |e| match ctx.view(e) {
                Ok(NodeView::Integer(n)) => n.to_i64().map(i128::from),
                _ => None,
            };
            if let (Some(a), Some(b), Some(c), Some(d)) =
                (small(*a), small(*b), small(*c), small(*d))
            {
                return Ok(a * d == b * c);
            }
            Ok(ctx.multiply(*a, *d)? == ctx.multiply(*b, *c)?)
        }
        _ => Ok(false),
    }
}
fn pending(ctx: &Ctx<'_>, op: &str, args: &[Value]) -> Result<Value, Error> {
    let e = expression(op, args, 0)?;
    if op == "exp" && shape(ctx, e)?.is_none() {
        return exp(ctx, args);
    }
    let s = square(ctx, e)?;
    let mut facts = Facts::default();
    facts.domain.standard = entries(ctx, op, &[e]);
    if op != "determinant" {
        facts.domain.shape = Some(s)
    } else {
        facts.bits = FactBits(FactBits::SCALAR);
        put(ctx, &mut facts, DET, e)
    }
    match op {
        "inverse" => {
            // Reject small, provably singular inputs at creation without elimination.
            let (a, _) = split_guards(ctx, e)?;
            let dense = explicit(ctx, a)?;
            // Matrix facts intersect every entry's standard domains. A
            // finite common domain rules out an extended-valued entry;
            // retain the conservative walk for unknowns and infinities.
            if dense
                && (!facts
                    .domain
                    .standard
                    .contains(verin_kernel::StandardDomain::FINITE)
                    || ctx.facts(a)?.bits.contains(FactBits::HAS_INFINITY))
                && ctx.may_be_infinite(a)?
            {
                return Err(Error::new(
                    ErrorKind::NotPolynomial,
                    "inverse requires finite entries; use a finite entry domain",
                ));
            }
            if dense && small_singular(ctx, a)? {
                return Err(singular());
            }
            put(ctx, &mut facts, INVERSE, e)
        }
        "matrix_power" => {
            let Some(Value::Integer(n)) = args.get(1) else {
                return Err(invalid("exponent", "use an integer exponent"));
            };
            put(ctx, &mut facts, POWER, e);
            put(ctx, &mut facts, INDEX, ctx.integer(n.clone())?)
        }
        "exp" => put(ctx, &mut facts, EXP, e),
        _ => {}
    }
    let operation = ctx
        .operation(op)
        .ok_or_else(|| invalid("matrix", "operation is not registered"))?;
    Ok(Value::Expr(ctx.pending(PendingSpec {
        operation,
        arguments: args.to_vec(),
        settings: ctx.settings().clone(),
        facts,
    })?))
}
fn explicit(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(
        matches!(ctx.view(e)?,NodeView::Call{function,..} if Some(function)==ctx.registry().function(matrix::MATRIX)),
    )
}
fn raw(ctx: &Ctx<'_>, op: &str, args: &[Expr]) -> Result<Expr, Error> {
    ctx.construct(
        ctx.registry()
            .function(op)
            .ok_or_else(|| invalid("matrix", "matrix function not registered"))?,
        args,
    )
}
fn invoke(ctx: &Ctx<'_>, op: &str, args: &[Expr]) -> Result<Expr, Error> {
    match ctx.call_named(
        op,
        &args.iter().copied().map(Value::Expr).collect::<Vec<_>>(),
    )? {
        Value::Expr(e) => Ok(e),
        _ => Err(invalid("matrix", "expected a matrix operation result")),
    }
}
fn det_guard(ctx: &Ctx<'_>, a: Expr) -> Result<(Expr, Vec<Expr>), Error> {
    let (d, mut g) = split_guards(ctx, invoke(ctx, "determinant", &[a])?)?;
    if is_zero(ctx, d)? {
        return Err(singular());
    }
    if !matches!(ctx.view(d)?, NodeView::Integer(_) | NodeView::Rational(_)) {
        g.push(ctx.construct_builtin(F::NotEqual, &[d, integer(ctx, 0)?])?)
    }
    Ok((d, g))
}

pub(super) fn shortcut(ctx: &Ctx<'_>, op: &str, args: &[Value]) -> Result<Option<Expr>, Error> {
    let a = expression(op, args, 0)?;
    // Explicit operands cannot carry pending shortcuts or symbolic heads.
    // Let the dense path force and split guards once, not twice.
    if explicit(ctx, a)?
        && (!matches!(op, "matrix_multiply" | "matrix_add" | "linear_solve")
            || explicit(ctx, expression(op, args, 1)?)?)
    {
        return Ok(None);
    }
    if matches!(op, "inverse" | "determinant") {
        if let Some(base) = get(ctx, a, INVERSE)? {
            let (d, g) = det_guard(ctx, base)?;
            let value = if op == "inverse" {
                ctx.force(base)?
            } else {
                ctx.power(d, integer(ctx, -1)?)?
            };
            return Ok(Some(with_guards(ctx, value, &g)?));
        }
        if let Some(base) = get(ctx, a, EXP)? {
            let value = if op == "determinant" {
                ctx.construct_builtin(F::Exp, &[invoke(ctx, "trace", &[base])?])?
            } else {
                invoke(
                    ctx,
                    "exp",
                    &[invoke(ctx, "matrix_multiply", &[integer(ctx, -1)?, base])?],
                )?
            };
            return Ok(Some(value));
        }
    }
    if op == "entry"
        && let Some(base) = get(ctx, a, POWER)?
        && let Some(index) = get(ctx, a, INDEX)?
        && let NodeView::Integer(n) = ctx.view(index)?
        && let Some(mut n) = n.to_i64().filter(|n| *n >= 0)
        && explicit(ctx, base)?
    {
        let dense = read_dense(ctx, op, base)?;
        let row = operations::size(args, 1, "row")?;
        let col = operations::size(args, 2, "column")?;
        if row >= dense.rows || col >= dense.columns {
            return Err(invalid("index", "the index is outside the matrix"));
        }
        if dense
            .entries
            .iter()
            .all(|&e| crate::symbolic::is_number(ctx, e) == Ok(true))
        {
            // Apply binary powers to just the requested basis vector.
            let mut entries = vec![integer(ctx, 0)?; dense.rows];
            entries[col] = integer(ctx, 1)?;
            let mut vector = matrix::build(ctx, dense.rows, 1, &entries)?;
            let mut factor = base;
            while n > 0 {
                ctx.check()?;
                if n & 1 == 1 {
                    vector = invoke(ctx, "matrix_multiply", &[factor, vector])?
                }
                n >>= 1;
                if n > 0 {
                    factor = invoke(ctx, "matrix_multiply", &[factor, factor])?
                }
            }
            return Ok(Some(read_dense(ctx, op, vector)?.entry(row, 0)));
        }
    }
    if op == "matrix_multiply" {
        let b = expression(op, args, 1)?;
        if shape(ctx, b)?.is_some() {
            if let Some(base) = get(ctx, a, INVERSE)? {
                // linear_solve also accepts singular systems; an inverse never does.
                let (_, g) = det_guard(ctx, base)?;
                return Ok(Some(with_guards(
                    ctx,
                    invoke(ctx, "linear_solve", &[base, b])?,
                    &g,
                )?));
            }
            if let Some(base) = get(ctx, a, POWER)?
                && let Some(index) = get(ctx, a, INDEX)?
                && let NodeView::Integer(n) = ctx.view(index)?
                && let Some(n) = n.to_i64().filter(|&n| (1..=64).contains(&n))
                && explicit(ctx, base)?
                && explicit(ctx, b)?
            {
                let mut result = b;
                for _ in 0..n {
                    ctx.check()?;
                    result = invoke(ctx, "matrix_multiply", &[base, result])?
                }
                return Ok(Some(result));
            }
            if let Some(base) = get(ctx, a, EXP)?
                && let Some(result) = propagate(ctx, base, b)?
            {
                return Ok(Some(result));
            }
        }
    }
    let x = ctx.force(a)?;
    let (value, _) = split_guards(ctx, x)?;
    if matches!(op, "matrix_add" | "matrix_multiply" | "linear_solve") {
        let y = ctx.force(expression(op, args, 1)?)?;
        let (right, _) = split_guards(ctx, y)?;
        let (s, t) = (shape(ctx, x)?, shape(ctx, y)?);
        if (s.is_some() && !explicit(ctx, value)?) || (t.is_some() && !explicit(ctx, right)?) {
            if op == "linear_solve" {
                let left = square(ctx, x)?;
                if left.0.first() != t.as_ref().and_then(|s| s.0.first()) {
                    return Err(mismatch());
                }
                let (_, guards) = det_guard(ctx, x)?;
                return Ok(Some(with_guards(ctx, raw(ctx, op, &[x, y])?, &guards)?));
            }
            if op == "matrix_add" && s != t {
                return Err(mismatch());
            }
            if op == "matrix_multiply"
                && let (Some(s), Some(t)) = (s, t)
                && s.0.get(1) != t.0.first()
            {
                return Err(mismatch());
            }
            if op == "matrix_multiply"
                && let NodeView::Call {
                    function,
                    arguments: [base],
                } = ctx.view(x)?
                && Some(function) == ctx.registry().function("matrix_exp")
                && let Some(result) = propagate(ctx, *base, y)?
            {
                return Ok(Some(result));
            }
            return raw(ctx, op, &[x, y]).map(Some);
        }
        return Ok(None);
    }
    if explicit(ctx, value)? || shape(ctx, value)?.is_none() {
        return Ok(None);
    }
    let mut input = vec![x];
    for arg in &args[1..] {
        if let Value::Integer(n) = arg {
            input.push(ctx.integer(n.clone())?)
        }
    }
    if op == "entry" {
        let dims = shape(ctx, x)?.ok_or_else(mismatch)?;
        for (i, d) in dims.0.iter().enumerate() {
            let index = operations::size(args, i + 1, "index")?;
            if let NodeView::Integer(n) = ctx.view(*d)?
                && n.to_i128().is_some_and(|n| index as i128 >= n)
            {
                return Err(invalid("index", "the index is outside the matrix"));
            }
        }
    } else if op != "transpose" {
        square(ctx, x)?;
    }
    let mut result = raw(ctx, op, &input)?;
    if op == "inverse"
        || op == "matrix_power" && matches!(args.get(1),Some(Value::Integer(n)) if n.is_negative())
    {
        let (_, g) = det_guard(ctx, x)?;
        result = with_guards(ctx, result, &g)?
    }
    Ok(Some(result))
}

/// Exact propagation if the exponential series terminates on the supplied
/// columns. Never return a truncated series when the next term is nonzero.
fn propagate(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Option<Expr>, Error> {
    if !explicit(ctx, a)? || !explicit(ctx, b)? {
        return Ok(None);
    }
    let m = read_dense(ctx, "exp", a)?;
    if m.rows > 32 {
        return Ok(None);
    }
    // A scalar shift can turn a Jordan block into a nilpotent matrix.
    // exp(d I + N)b = exp(d) exp(N)b; the recursive call has zero diagonal.
    if m.rows > 0
        && let d = m.entries[0]
        && matches!(ctx.view(d)?,NodeView::Integer(n) if !n.is_zero())
        && (1..m.rows).all(|i| m.entry(i, i) == d)
    {
        let mut entries = m.entries.clone();
        for i in 0..m.rows {
            entries[i * (m.rows + 1)] = integer(ctx, 0)?;
        }
        let shifted = matrix::build(ctx, m.rows, m.rows, &entries)?;
        if let Some(action) = propagate(ctx, shifted, b)? {
            return invoke(
                ctx,
                "matrix_multiply",
                &[ctx.construct_builtin(F::Exp, &[d])?, action],
            )
            .map(Some);
        }
    }
    let mut term = b;
    let mut out = b;
    for k in 1..=m.rows {
        ctx.check()?;
        term = invoke(ctx, "matrix_multiply", &[a, term])?;
        if !explicit(ctx, term)? {
            return Ok(None);
        }
        let v = read_dense(ctx, "exp", term)?;
        if v.entries.iter().all(|&t| is_zero(ctx, t) == Ok(true)) {
            return Ok(Some(out));
        }
        let scale = ctx.power(integer(ctx, k as i64)?, integer(ctx, -1)?)?;
        term = invoke(ctx, "matrix_multiply", &[scale, term])?;
        out = invoke(ctx, "matrix_add", &[out, term])?;
    }
    Ok(None)
}
pub(super) fn exp(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let a = ctx.force(expression("exp", args, 0)?)?;
    if shape(ctx, a)?.is_none() {
        return Ok(Value::Expr(ctx.construct_builtin(F::Exp, &[a])?));
    }
    square(ctx, a)?;
    let (value, g) = split_guards(ctx, a)?;
    if explicit(ctx, value)? {
        let m = read_dense(ctx, "exp", value)?;
        if m.entries
            .iter()
            .enumerate()
            .all(|(i, &x)| i / m.rows == i % m.rows || is_zero(ctx, x) == Ok(true))
        {
            let mut entries = m.entries;
            for i in 0..m.rows {
                let j = i * (m.rows + 1);
                entries[j] = ctx.construct_builtin(F::Exp, &[entries[j]])?
            }
            return Ok(Value::Expr(with_guards(
                ctx,
                matrix::build(ctx, m.rows, m.rows, &entries)?,
                &g,
            )?));
        }
        if m.rows <= 8 {
            let identity = operations::power::power_of(ctx, &m, 0)?;
            if let Some(result) = propagate(ctx, value, identity)? {
                return Ok(Value::Expr(with_guards(ctx, result, &g)?));
            }
        }
    }
    Ok(Value::Expr(raw(ctx, "matrix_exp", &[a])?))
}

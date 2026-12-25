//! Preflight checks and structural matrix operations. Pending metadata is
//! local to the workspace: each slot names the operand, never an answer.
use crate::{
    matrix::{self, read_dense, split_guards, with_guards},
    operations::{self, expression, invalid, inverse::singular},
    symbolic::{integer, is_zero},
};
use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, FactBits, FactSlotDescriptor, FactValue,
    Facts, FunctionDescriptor, FunctionId, Integer, NodeView, PropertyValue, Rational,
    RegistrationError, RegistryBuilder, Shape, Value,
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
    let operation = match slot {
        DET => "determinant",
        INVERSE => "inverse",
        EXP => "exp",
        POWER | INDEX => "matrix_power",
        _ => return Ok(None),
    };
    if !ctx
        .pending_operation(e)?
        .is_some_and(|id| ctx.registry().operation_name(id) == operation)
    {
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
pub(crate) fn annotate(
    ctx: &Ctx<'_>,
    op: &str,
    e: Expr,
    args: &[Value],
    facts: &mut Facts,
) -> Result<(), Error> {
    facts.domain.standard = entries(ctx, op, &[e]);
    match op {
        "inverse" => put(ctx, facts, INVERSE, e),
        "determinant" => put(ctx, facts, DET, e),
        "exp" => put(ctx, facts, EXP, e),
        "matrix_power" => {
            put(ctx, facts, POWER, e);
            if let Some(Value::Integer(n)) = args.get(1) {
                put(ctx, facts, INDEX, ctx.integer(n.clone())?)
            }
        }
        _ => {}
    }
    Ok(())
}
pub(crate) fn explicit(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(
        matches!(ctx.view(e)?,NodeView::Call{function,..} if Some(function)==ctx.registry().function(matrix::MATRIX) || Some(function)==ctx.registry().function(matrix::SYMMETRIC_MATRIX)),
    )
}
pub(crate) fn raw(ctx: &Ctx<'_>, op: &str, args: &[Expr]) -> Result<Expr, Error> {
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
fn finite_entries(ctx: &Ctx<'_>, a: Expr) -> Result<bool, Error> {
    let facts = ctx.facts(a)?;
    Ok(
        facts.domain.standard.0 & verin_kernel::StandardDomain::FINITE != 0
            && !facts.bits.contains(FactBits::HAS_INFINITY),
    )
}

fn det_guard(ctx: &Ctx<'_>, a: Expr) -> Result<(Expr, Vec<Expr>), Error> {
    if operations::inverse::square_product_has_rank_deficit(ctx, a)? {
        return Err(singular());
    }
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
    if explicit(ctx, a)? {
        let right = match op {
            "matrix_multiply" | "matrix_add" | "linear_solve" => Some(expression(op, args, 1)?),
            _ => None,
        };
        if match right {
            None => true,
            Some(b) => {
                explicit(ctx, b)?
                    || (op == "matrix_multiply"
                        && crate::geometry::explicit_vector(ctx, b)?.is_some())
            }
        } {
            return Ok(None);
        }
    }
    if matches!(op, "inverse" | "determinant") {
        if let Some(base) = get(ctx, a, INVERSE)?
            && finite_entries(ctx, base)?
        {
            let (d, g) = det_guard(ctx, base)?;
            let value = if op == "inverse" {
                ctx.force(base)?
            } else {
                ctx.power(d, integer(ctx, -1)?)?
            };
            return Ok(Some(with_guards(ctx, value, &g)?));
        }
        if let Some(base) = get(ctx, a, EXP)?
            && finite_entries(ctx, base)?
        {
            let value = if op == "determinant" {
                let trace = invoke(ctx, "trace", &[base])?;
                let (trace, guards) = matrix::split_guards(ctx, trace)?;
                with_guards(ctx, ctx.construct_builtin(F::Exp, &[trace])?, &guards)?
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
        // A power of two already forms the entire result in the final
        // squaring. Memoize it instead of multiplying by a basis vector.
        && !(n as u64).is_power_of_two()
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
        // These shortcuts take a matrix right operand. A Vector uses the
        // dense matrix-vector path after observing the left operand.
        if shape(ctx, b)?.is_some_and(|s| s.0.len() == 2) {
            if let Some(base) = get(ctx, a, INVERSE)?
                && finite_entries(ctx, base)?
            {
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
        if op == "matrix_multiply"
            && s.as_ref().is_some_and(|s| s.0.len() == 2)
            && t.as_ref().is_some_and(|t| t.0.len() == 1)
        {
            return Ok(None);
        }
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
    quadratic_action(ctx, a, b)
}

/// If A²B = q B, the even and odd series on these columns split into
/// scalar trigonometric or hyperbolic series. The relation is verified on
/// every entry, rather than inferred from one component or an approximation.
fn quadratic_action(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Option<Expr>, Error> {
    let matrix = read_dense(ctx, "exp", a)?;
    let columns = read_dense(ctx, "exp", b)?;
    if matrix.rows > 8 || columns.columns > 8 {
        return Ok(None);
    }
    let rational = |e| {
        Ok::<_, Error>(match ctx.view(e)? {
            NodeView::Integer(n) => Some(Rational::from_integer(n.clone())),
            NodeView::Rational(q) => Some(q.clone()),
            _ => None,
        })
    };
    for &entry in matrix.entries.iter().chain(&columns.entries) {
        if rational(entry)?.is_none() {
            return Ok(None);
        }
    }
    let ab = invoke(ctx, "matrix_multiply", &[a, b])?;
    let aab = invoke(ctx, "matrix_multiply", &[a, ab])?;
    let square = read_dense(ctx, "exp", aab)?;
    let mut ratio = None;
    for (&x, &y) in columns.entries.iter().zip(&square.entries) {
        ctx.check()?;
        let (Some(x), Some(y)) = (rational(x)?, rational(y)?) else {
            return Ok(None);
        };
        if x.is_zero() {
            if !y.is_zero() {
                return Ok(None);
            }
        } else if let Some(q) = &ratio {
            if y != x.multiply(q, ctx.run())? {
                return Ok(None);
            }
        } else {
            ratio = Some(y.divide(&x, ctx.run())?);
        }
    }
    let Some(q) = ratio.filter(|q| !q.is_zero()) else {
        return Ok(None);
    };
    let (even, odd) = if q.signum() < 0 {
        ("cos", "sin")
    } else {
        ("cosh", "sinh")
    };
    let (Some(even), Some(odd)) = (ctx.registry().function(even), ctx.registry().function(odd))
    else {
        return Ok(None);
    };
    let half = ctx.rational(Rational::new(
        Integer::ONE,
        Integer::from_i64(2),
        ctx.run(),
    )?)?;
    let root = ctx.power(ctx.rational(q.abs())?, half)?;
    let scale = ctx.multiply(
        ctx.construct(odd, &[root])?,
        ctx.power(root, integer(ctx, -1)?)?,
    )?;
    let even = invoke(ctx, "matrix_multiply", &[ctx.construct(even, &[root])?, b])?;
    let odd = invoke(ctx, "matrix_multiply", &[scale, ab])?;
    invoke(ctx, "matrix_add", &[even, odd]).map(Some)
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

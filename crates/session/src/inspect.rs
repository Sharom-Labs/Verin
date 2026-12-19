use super::{fields, invalid, list, number, text};
use verin::{
    Ctx, Decorations, Error, EvidenceLevel, Expr, FunctionId, NodeView, RuleTheorem, Value,
};
use verin_checking::RecordedStep;

fn expressions(es: &[Expr]) -> Value {
    list(es.iter().copied().map(Value::Expr))
}
fn cites(rules: &[RuleTheorem]) -> Value {
    list(rules.iter().map(|r| text(&r.0)))
}
fn function(ctx: &Ctx<'_>, id: FunctionId) -> Result<Value, Error> {
    let f = ctx
        .registry()
        .function_descriptor(id)
        .ok_or_else(|| invalid("function", "use a registered function"))?;
    Ok(fields([
        ("name", text(&f.name)),
        ("decorations", decorations(&f.decorations)),
    ]))
}
fn decorations(d: &Decorations) -> Value {
    let marks = |ms: &[verin::Mark]| list(ms.iter().map(|m| text(&format!("{m:?}"))));
    fields([
        ("over", marks(&d.over)),
        ("under", marks(&d.under)),
        (
            "left_superscript",
            d.left_superscript.as_deref().map_or(Value::Nothing, text),
        ),
        (
            "left_subscript",
            d.left_subscript.as_deref().map_or(Value::Nothing, text),
        ),
        ("primes", number(d.primes.into())),
    ])
}
/// One level only: callers traverse shared nodes by handle. Neither force
/// nor pass a noncanonical input through construction just to inspect it.
pub fn structure(ctx: &Ctx<'_>, e: Expr) -> Result<Value, Error> {
    let mut head = Value::Nothing;
    let mut args = vec![];
    let mut atom = Value::Nothing;
    let kind = match ctx.view(e)? {
        NodeView::Integer(i) => {
            atom = Value::Integer(i.clone());
            "integer"
        }
        NodeView::Rational(q) => {
            atom = fields([
                ("numerator", Value::Integer(q.numerator().clone())),
                ("denominator", Value::Integer(q.denominator().clone())),
            ]);
            "rational"
        }
        NodeView::Symbol(id) => {
            let s = ctx.symbol_definition(id)?;
            atom = fields([
                ("name", text(s.name)),
                ("domain", s.domain.map_or(Value::Nothing, Value::Expr)),
                ("decorations", decorations(s.decorations)),
                ("fresh", Value::Bool(s.fresh.is_some())),
            ]);
            "symbol"
        }
        NodeView::Function(id) => {
            atom = function(ctx, id)?;
            "function"
        }
        NodeView::Call {
            function,
            arguments,
        } => {
            head = Value::Expr(ctx.function_value(function)?);
            args.extend_from_slice(arguments);
            "call"
        }
        NodeView::Apply { head: h, arguments } => {
            head = Value::Expr(h);
            args.extend_from_slice(arguments);
            "apply"
        }
        NodeView::Slot(i) => {
            atom = number(i as usize);
            "slot"
        }
        NodeView::Lambda { arity, body } => {
            atom = number(arity as usize);
            args.push(body);
            "lambda"
        }
        NodeView::Guarded { value, conditions } => {
            args.push(value);
            args.extend_from_slice(conditions);
            "guarded"
        }
        NodeView::Operator { name, formula } => {
            atom = name.map_or(Value::Nothing, text);
            args.push(formula);
            "operator"
        }
        NodeView::Pending(_) => "pending",
    };
    Ok(fields([
        ("kind", text(kind)),
        ("head", head),
        ("arguments", expressions(&args)),
        ("atom", atom),
    ]))
}

pub fn certificate(ctx: &Ctx<'_>, value: &Value) -> Result<Value, Error> {
    let Value::Certificate(c) = value else {
        return Err(invalid("certificate", "pass a certificate value"));
    };
    ctx.check_handle(c.claim)?;
    for &e in &c.payload {
        ctx.check_handle(e)?;
    }
    let d = ctx
        .registry()
        .certificate_kind_descriptor(c.kind)
        .ok_or_else(|| invalid("certificate", "use a registered certificate kind"))?;
    Ok(fields([
        ("kind", text(&d.name)),
        ("version", number(d.format_version as usize)),
        ("claim", Value::Expr(c.claim)),
        ("payload", expressions(&c.payload)),
        ("cites", cites(&c.cites)),
    ]))
}

pub fn step(ctx: &Ctx<'_>, s: &RecordedStep) -> Result<Value, Error> {
    Ok(match s {
        RecordedStep::Operation(op) => fields([
            ("kind", text("operation")),
            (
                "operation",
                text(ctx.registry().operation_name(op.operation)),
            ),
            ("inputs", Value::List(op.inputs.clone())),
            ("output", op.output.clone()),
            (
                "rule",
                op.rule.as_ref().map_or(Value::Nothing, |r| text(&r.0)),
            ),
            (
                "certificate",
                op.certificate
                    .clone()
                    .map_or(Value::Nothing, |c| Value::Certificate(Box::new(c))),
            ),
        ]),
        RecordedStep::Construction(c) => fields([
            ("kind", text("construction")),
            ("function", function(ctx, c.function)?),
            ("arguments", expressions(&c.arguments)),
            ("output", Value::Expr(c.output)),
            ("conditions", expressions(&c.conditions)),
            (
                "assumed",
                list(c.assumed.iter().map(|(e, f)| {
                    fields([
                        ("expression", Value::Expr(*e)),
                        ("bits", number(f.bits.0 as usize)),
                        ("standard", number(f.domain.standard.0.into())),
                        (
                            "custom",
                            f.domain.custom.map_or(Value::Nothing, Value::Expr),
                        ),
                        (
                            "shape",
                            f.domain
                                .shape
                                .as_ref()
                                .map_or(Value::Nothing, |s| expressions(&s.0)),
                        ),
                    ])
                })),
            ),
            ("theorems", cites(&c.theorems)),
        ]),
    })
}

/// Check a recorded construction with the existing checker, or an operation
/// with its own certificate. A log entry alone is not evidence of correctness.
pub fn check_recorded_step(ctx: &Ctx<'_>, step: &RecordedStep) -> Result<EvidenceLevel, Error> {
    match step {
        RecordedStep::Construction(step) => verin_checking::check_step(ctx, step),
        RecordedStep::Operation(step) => match &step.certificate {
            Some(certificate) => verin_checking::check_certificate(ctx, certificate),
            None => Ok(EvidenceLevel::Unsupported),
        },
    }
}

/// The first refutation in this trace. An unsupported or inconclusive step
/// does not establish a wrong result.
pub fn first_refuted<'a>(
    ctx: &Ctx<'_>,
    steps: impl IntoIterator<Item = &'a RecordedStep>,
) -> Result<Option<usize>, Error> {
    for (index, step) in steps.into_iter().enumerate() {
        ctx.check()?;
        match check_recorded_step(ctx, step) {
            Ok(_) => {}
            Err(Error {
                kind: verin::ErrorKind::ClaimRefuted { .. },
                ..
            }) => return Ok(Some(index)),
            Err(error) => return Err(error),
        }
    }
    Ok(None)
}

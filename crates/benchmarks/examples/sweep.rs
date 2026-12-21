//! One operation on inputs given as text, measured like a workload: the
//! Verin side of `just bench-mathematica` (size sweeps and per-call
//! overhead). Not a workload: nothing is stored or judged here.
//!
//! `cargo run --release -p verin-benchmarks --example sweep -- REQUEST.json`
//!
//! The request names an `operation` and its inputs as Verin text
//! (`expressions`, `variables`, `matrix` and `right_side` rows, `order`,
//! `at`, `up_to`, and `to`) and how many measured `repeats` to run after
//! one unmeasured warm-up. `functions` declares undefined complex-valued
//! functions before parsing; `expand_inputs` expands the inputs in setup.
//! An optional `point` (symbol name to value text) evaluates every result
//! exactly to make a fingerprint for comparison when the full result is too
//! long. Prints one JSON
//! object: instructions and wall nanoseconds per repeat, the result in code
//! form (unless `"print": false`), and the fingerprint.

use std::cell::RefCell;

use serde_json::{Value, json};
use verin::*;
use verin_benchmarks::session::{self, Session};

#[path = "sweep/rational_point.rs"]
mod rational_point;

thread_local! {
    static REQUEST: RefCell<Value> = const { RefCell::new(Value::Null) };
    static SIMPLIFY_RESULT: RefCell<Value> = const { RefCell::new(Value::Null) };
    static FINGERPRINT: RefCell<Option<String>> = const { RefCell::new(None) };
}

fn invalid(message: impl Into<String>) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "request".to_string(),
        },
        message.into(),
    )
}

fn field(request: &Value, name: &str) -> Result<String, Error> {
    request
        .get(name)
        .and_then(Value::as_str)
        .map(str::to_string)
        .ok_or_else(|| invalid(format!("the request needs text {name:?}")))
}

fn texts(request: &Value, name: &str) -> Vec<String> {
    request
        .get(name)
        .and_then(Value::as_array)
        .map(|items| {
            items
                .iter()
                .filter_map(Value::as_str)
                .map(str::to_string)
                .collect()
        })
        .unwrap_or_default()
}

fn parse(ctx: &Ctx<'_>, source: &str) -> Result<Expr, Error> {
    ctx.parse(source, ParseOptions::default())
}

fn code(ctx: &Ctx<'_>, e: Expr) -> Result<String, Error> {
    ctx.to_text(
        e,
        ToTextOptions {
            form: Some(ToTextForm::Code),
            ..Default::default()
        },
    )
}

fn matrix(ctx: &Ctx<'_>, request: &Value, key: &str) -> Result<Expr, Error> {
    let rows = request
        .get(key)
        .and_then(Value::as_array)
        .ok_or_else(|| invalid(format!("the request needs {key} rows")))?;
    let mut built = Vec::with_capacity(rows.len());
    for row in rows {
        let entries = row
            .as_array()
            .ok_or_else(|| invalid("a matrix row is not a list"))?;
        let mut parsed = Vec::with_capacity(entries.len());
        for entry in entries {
            parsed.push(parse(ctx, entry.as_str().unwrap_or("0"))?);
        }
        built.push(parsed);
    }
    ctx.matrix(&built, MatrixOptions::default())
}

fn symbols(ctx: &Ctx<'_>, names: &[String]) -> Result<Vec<Expr>, Error> {
    names
        .iter()
        .map(|name| ctx.symbol(name, SymbolOptions::default()))
        .collect()
}

/// `count` small builds and operations in a loop, the per-call overhead
/// items: `expand((x + k)*(y + k))` or `cancel((x**2 - k**2)/(x - k))`
/// for `k = 1, ..., count`. Returns how many results were sums.
fn small_calls(session: &Session<'_, '_>, count: usize, cancel: bool) -> Result<Vec<Expr>, Error> {
    let ctx = session.ctx();
    let x = ctx.symbol("x", SymbolOptions::default())?;
    let y = ctx.symbol("y", SymbolOptions::default())?;
    let two = ctx.integer(Integer::from_i64(2))?;
    let minus_one = ctx.integer(Integer::from_i64(-1))?;
    session.measure(|| {
        let mut last = x;
        for k in 1..=count {
            let k = ctx.integer(Integer::from_i64(k as i64))?;
            let result = if cancel {
                let numerator = ctx.add(
                    ctx.power(x, two)?,
                    ctx.multiply(minus_one, ctx.power(k, two)?)?,
                )?;
                let denominator = ctx.add(x, ctx.multiply(minus_one, k)?)?;
                let quotient = ctx.multiply(numerator, ctx.power(denominator, minus_one)?)?;
                ctx.cancel(quotient, CancelOptions::default())?
            } else {
                ctx.expand(
                    ctx.multiply(ctx.add(x, k)?, ctx.add(y, k)?)?,
                    ExpandOptions::default(),
                )?
            };
            last = std::hint::black_box(ctx.force(result)?);
        }
        Ok::<_, Error>(vec![last])
    })
}

fn run(session: &Session<'_, '_>, request: &Value) -> Result<Vec<Expr>, Error> {
    let ctx = session.ctx();
    let operation = field(request, "operation")?;
    if let Some(domains) = request.get("symbol_domains").and_then(Value::as_object) {
        for (name, domain) in domains {
            let domain = domain
                .as_str()
                .ok_or_else(|| invalid("symbol domains must be text"))?;
            ctx.symbol(
                name,
                SymbolOptions {
                    domain: Some(parse(ctx, domain)?),
                    ..Default::default()
                },
            )?;
        }
    }
    let functions = texts(request, "functions");
    if !functions.is_empty() {
        let domain = parse(ctx, "Functions(Complexes, ())")?;
        for name in functions {
            ctx.symbol(
                &name,
                SymbolOptions {
                    domain: Some(domain),
                    ..Default::default()
                },
            )?;
        }
    }
    let expressions = texts(request, "expressions")
        .iter()
        .map(|source| parse(ctx, source))
        .collect::<Result<Vec<_>, _>>()?;
    // Setup, not measured: `"expand_inputs": true` expands every input.
    let expressions = if request.get("expand_inputs").and_then(Value::as_bool) == Some(true) {
        expressions
            .into_iter()
            .map(|e| ctx.force(ctx.expand(e, ExpandOptions::default())?))
            .collect::<Result<Vec<_>, _>>()?
    } else {
        expressions
    };
    let variables = symbols(ctx, &texts(request, "variables"))?;
    let first = || {
        expressions
            .first()
            .copied()
            .ok_or_else(|| invalid("the request needs an expression"))
    };
    let variable = || {
        variables
            .first()
            .copied()
            .ok_or_else(|| invalid("the request needs a variable"))
    };
    let optional = |name: &str| -> Result<Option<Expr>, Error> {
        request
            .get(name)
            .and_then(Value::as_str)
            .map(|source| parse(ctx, source))
            .transpose()
    };
    // Forced inside the measured region: a deferred result is not an answer.
    let one = |e: Expr| Ok(vec![ctx.force(e)?]);
    match operation.as_str() {
        "numeric" | "numeric_determinant" | "numeric_linear_solve" | "numeric_eigenvalues" => {
            let digits = request
                .get("digits")
                .and_then(Value::as_u64)
                .filter(|&digits| digits > 0)
                .ok_or_else(|| invalid("expected positive digits"))?;
            let approximate = |e| {
                ctx.numeric(
                    e,
                    NumericOptions {
                        digits: Some(Integer::from_u64(digits)),
                        ..Default::default()
                    },
                )
            };
            if operation == "numeric" {
                let e = first()?;
                return session.measure(|| Ok(vec![approximate(e)?]));
            }
            let a = matrix(ctx, request, "matrix")?;
            if operation == "numeric_determinant" {
                return session.measure(|| {
                    let value = ctx.force(ctx.determinant(a, DeterminantOptions::default())?)?;
                    Ok(vec![approximate(value)?])
                });
            }
            if operation == "numeric_eigenvalues" {
                // The scaling workload uses real symmetric exact matrices.
                // This is an exact characteristic polynomial + isolation
                // pipeline, not an approximate matrix eigensolver.
                let x = ctx.symbol("x", SymbolOptions::default())?;
                return session.measure(|| {
                    let p = ctx.force(ctx.characteristic_polynomial(
                        a,
                        x,
                        CharacteristicPolynomialOptions::default(),
                    )?)?;
                    ctx.real_roots(p, x, RealRootsOptions::default())?
                        .into_iter()
                        .map(approximate)
                        .collect()
                });
            }
            let b = matrix(ctx, request, "right_side")?;
            let len = request["matrix"].as_array().map_or(0, Vec::len);
            session.measure(|| {
                let x = ctx.force(ctx.linear_solve(a, b, LinearSolveOptions::default())?)?;
                (0..len)
                    .map(|i| {
                        approximate(ctx.entry(
                            x,
                            &Integer::from_u64(i as u64),
                            &Integer::ZERO,
                            EntryOptions::default(),
                        )?)
                    })
                    .collect()
            })
        }
        "expand" => {
            let e = first()?;
            session.measure(|| one(ctx.expand(e, ExpandOptions::default())?))
        }
        "multiply_expand" => {
            let (f, g) = (first()?, expressions[1]);
            session.measure(|| one(ctx.expand(ctx.multiply(f, g)?, ExpandOptions::default())?))
        }
        "factor" => {
            let e = first()?;
            session.measure(|| one(ctx.factor(e, FactorOptions::default())?))
        }
        "apart" => {
            let e = first()?;
            let x = variable()?;
            session.measure(|| one(ctx.apart(e, x, ApartOptions::default())?))
        }
        "gcd" => {
            let (f, g) = (first()?, expressions[1]);
            session.measure(|| one(ctx.gcd(f, g, GcdOptions::default())?))
        }
        "groebner_basis" => {
            let order = match field(request, "order")?.as_str() {
                "lexicographic" => GroebnerBasisOrder::Lexicographic,
                "graded_lexicographic" => GroebnerBasisOrder::GradedLexicographic,
                _ => GroebnerBasisOrder::GradedReverseLexicographic,
            };
            let options = GroebnerBasisOptions {
                order,
                ..Default::default()
            };
            session.measure(|| ctx.groebner_basis(&expressions, &variables, options))
        }
        "determinant" => {
            let m = matrix(ctx, request, "matrix")?;
            session.measure(|| one(ctx.determinant(m, DeterminantOptions::default())?))
        }
        "inverse" => {
            let m = matrix(ctx, request, "matrix")?;
            session.measure(|| one(ctx.inverse(m, InverseOptions::default())?))
        }
        "simplify" => {
            let e = first()?;
            let strategy = match request.get("strategy").and_then(Value::as_str) {
                None | Some("passes") => SimplifyStrategy::Passes,
                Some("search") => SimplifyStrategy::Search,
                _ => return Err(invalid("simplify strategy must be passes or search")),
            };
            let budget = request
                .get("budget_ms")
                .map(|ms| {
                    ms.as_u64()
                        .filter(|&ms| ms > 0)
                        .map(|ms| Budget::Time(std::time::Duration::from_millis(ms)))
                        .ok_or_else(|| invalid("budget_ms must be a positive integer"))
                })
                .transpose()?;
            let options = SimplifyOptions {
                strategy,
                budget,
                ..Default::default()
            };
            session.measure(|| one(ctx.simplify(e, options)?))
        }
        "linear_solve" => {
            let m = matrix(ctx, request, "matrix")?;
            let rhs = matrix(ctx, request, "right_side")?;
            session.measure(|| one(ctx.linear_solve(m, rhs, LinearSolveOptions::default())?))
        }
        "matrix_rank" => {
            let m = matrix(ctx, request, "matrix")?;
            let rank = session.measure(|| ctx.rank(m, RankOptions::default()))?;
            Ok(vec![ctx.integer(rank)?])
        }
        "null_space" => {
            let m = matrix(ctx, request, "matrix")?;
            session.measure(|| ctx.null_space(m, NullSpaceOptions::default()))
        }
        "characteristic_polynomial" | "matrix_spectrum" => {
            let m = matrix(ctx, request, "matrix")?;
            let x = variable()?;
            let spectrum = operation == "matrix_spectrum";
            session.measure(|| {
                let p = ctx.characteristic_polynomial(
                    m,
                    x,
                    CharacteristicPolynomialOptions::default(),
                )?;
                let p = ctx.force(p)?;
                if spectrum {
                    ctx.all_roots(p, x, AllRootsOptions::default())
                } else {
                    Ok(vec![p])
                }
            })
        }
        "derivative" => {
            let (e, x) = (first()?, variable()?);
            let order = request
                .get("derivative_order")
                .and_then(Value::as_u64)
                .ok_or_else(|| invalid("derivative_order must be a nonnegative integer"))?;
            let options = DerivativeOptions {
                order: Integer::from_u64(order),
                ..Default::default()
            };
            session.measure(|| one(ctx.derivative(e, x, options)?))
        }
        "sum" => {
            let (e, x) = (first()?, variable()?);
            let bounds = (
                optional("lower")?.ok_or_else(|| invalid("sum needs a lower endpoint"))?,
                optional("upper")?.ok_or_else(|| invalid("sum needs an upper endpoint"))?,
            );
            session.measure(|| one(ctx.sum(e, x, bounds, SumOptions::default())?))
        }
        "integrate" => {
            let (e, x) = (first()?, variable()?);
            let over = match (optional("lower")?, optional("upper")?) {
                (None, None) => None,
                (Some(lo), Some(hi)) => Some((lo, hi).into_value()),
                _ => return Err(invalid("definite integration needs both endpoints")),
            };
            session.measure(|| {
                one(ctx.integrate(
                    e,
                    x,
                    IntegrateOptions {
                        over: over.clone(),
                        ..Default::default()
                    },
                )?)
            })
        }
        "solve" => {
            let zero = ctx.integer(Integer::from_i64(0))?;
            let parts = expressions
                .iter()
                .map(|&e| ctx.construct_builtin(BuiltinFunction::Equal, &[e, zero]))
                .collect::<Result<Vec<_>, _>>()?;
            let system = ctx.construct_builtin(BuiltinFunction::And, &parts)?;
            session.measure(|| one(ctx.solve(system, &variables, SolveOptions::default())?))
        }
        "series" => {
            let (e, x) = (first()?, variable()?);
            let options = SeriesExpansionOptions {
                at: optional("at")?,
                up_to: optional("up_to")?,
                ..Default::default()
            };
            session.measure(|| one(ctx.series_expansion(e, x, options)?))
        }
        "limit" => {
            let (e, x) = (first()?, variable()?);
            let side = match request.get("side").and_then(Value::as_str) {
                Some("right") => LimitSide::Right,
                Some("left") => LimitSide::Left,
                _ => LimitSide::Both,
            };
            let options = LimitOptions {
                to: optional("to")?,
                side,
                ..Default::default()
            };
            session.measure(|| one(ctx.limit(e, x, options)?))
        }
        // Not a measurement: the inputs in code form, for translating
        // Verin's one-line results into Wolfram Language.
        "code" => session.measure(|| Ok(expressions.clone())),
        "small_calls" => {
            let count = request.get("count").and_then(Value::as_u64).unwrap_or(1000);
            let cancel = request
                .get("cancel")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            small_calls(session, count as usize, cancel)
        }
        other => Err(invalid(format!("unknown operation {other:?}"))),
    }
}

/// The results evaluated at the request's point, exactly.
fn fingerprint(ctx: &Ctx<'_>, request: &Value, results: &[Expr]) -> Result<Option<String>, Error> {
    let Some(point) = request.get("point").and_then(Value::as_object) else {
        return Ok(None);
    };
    let mut replacements = Vec::with_capacity(point.len());
    for (name, value) in point {
        let symbol = ctx.symbol(name, SymbolOptions::default())?;
        replacements.push((symbol, parse(ctx, value.as_str().unwrap_or("0"))?));
    }
    if matches!(
        request["operation"].as_str(),
        Some("expand" | "multiply_expand" | "gcd" | "determinant")
    ) && let [result] = results
        && let Some(value) = rational_point::evaluate(ctx, *result, &replacements)?
    {
        return Ok(Some(code(ctx, ctx.rational(value)?)?));
    }
    let mut values = Vec::with_capacity(results.len());
    for &result in results {
        let value = ctx.substitute(result, &replacements, SubstituteOptions::default())?;
        // The matrix entries are already evaluated by substitution. Expand
        // is deferred and applying it to the matrix would fail during printing.
        let value = if request["operation"] == "inverse" {
            ctx.force(value)?
        } else {
            ctx.force(ctx.expand(value, ExpandOptions::default())?)?
        };
        values.push(code(ctx, value)?);
    }
    Ok(Some(values.join("; ")))
}

fn program(session: &Session<'_, '_>) -> Result<String, Error> {
    let request = REQUEST.with(|cell| cell.borrow().clone());
    let mut results = run(session, &request)?;
    let ctx = session.ctx();
    if request.get("operation").and_then(Value::as_str) == Some("series") {
        for result in &mut results {
            *result = ctx.without_big_o(*result, WithoutBigOOptions::default())?;
        }
    }
    if matches!(
        request["operation"].as_str(),
        Some("numeric" | "numeric_determinant" | "numeric_linear_solve" | "numeric_eigenvalues")
    ) {
        let boxes = results
            .into_iter()
            .map(|e| verin_benchmarks::numeric_witness::enclosure_witness(ctx, e))
            .collect::<Result<Vec<_>, _>>()?;
        return Ok(json!(boxes).to_string());
    }
    let print = request
        .get("print")
        .and_then(Value::as_bool)
        .unwrap_or(true);
    let printed = if print {
        results
            .iter()
            .map(|&e| code(ctx, e))
            .collect::<Result<Vec<_>, _>>()?
            .join("; ")
    } else {
        String::new()
    };
    if request.get("operation").and_then(Value::as_str) == Some("simplify") {
        let result = results[0];
        let complete = ctx.is_complete(result, IsCompleteOptions::default())?;
        let (value, conditions) = match ctx.view(result)? {
            NodeView::Guarded { value, conditions } => (value, conditions),
            _ => (result, &[][..]),
        };
        let conditions = conditions
            .iter()
            .map(|&condition| code(ctx, condition))
            .collect::<Result<Vec<_>, _>>()?;
        let value = if complete {
            Some(code(ctx, value)?)
        } else {
            None
        };
        SIMPLIFY_RESULT.with(|cell| {
            *cell.borrow_mut() = json!({
                "complete": complete, "value": value, "conditions": conditions,
            })
        });
    }
    let fingerprint = fingerprint(ctx, &request, &results)?;
    FINGERPRINT.with(|cell| *cell.borrow_mut() = fingerprint);
    Ok(printed)
}

fn main() {
    let path = std::env::args().nth(1).expect("usage: sweep REQUEST.json");
    let content = std::fs::read_to_string(&path).expect("cannot read the request");
    let request: Value = serde_json::from_str(&content).expect("the request is not JSON");
    let floor: Vec<Option<u64>> = (0..3)
        .map(|_| {
            session::execute(session::empty)
                .ok()
                .and_then(|e| e.sample.instructions)
        })
        .collect();
    // The driver bounds the whole batch. Each request still gets its own
    // fresh session and individually measured operation.
    let output = match request {
        Value::Array(requests) => Value::Array(
            requests
                .into_iter()
                .map(|request| measure(request, &floor))
                .collect(),
        ),
        request => measure(request, &floor),
    };
    println!("{output}");
}

fn measure(request: Value, floor: &[Option<u64>]) -> Value {
    FINGERPRINT.with(|cell| *cell.borrow_mut() = None);
    SIMPLIFY_RESULT.with(|cell| *cell.borrow_mut() = Value::Null);
    let repeats = request.get("repeats").and_then(Value::as_u64).unwrap_or(3) as usize;
    let warm_up = request
        .get("warm_up")
        .and_then(Value::as_bool)
        .unwrap_or(true);
    let simplify = request.get("operation").and_then(Value::as_str) == Some("simplify");
    REQUEST.with(|cell| *cell.borrow_mut() = request);
    let mut instructions = Vec::new();
    let mut wall = Vec::new();
    let mut result = None;
    let mut error = None;
    let mut simplify_result = Value::Null;
    let mut simplify_stable = true;
    for repeat in usize::from(!warm_up)..=repeats {
        match session::execute(program) {
            Ok(execution) => {
                if repeat > 0 {
                    instructions.push(execution.sample.instructions);
                    wall.push(execution.sample.wall_nanoseconds);
                }
                if !simplify {
                    result.get_or_insert(execution.result);
                } else if repeat > 0 {
                    let current = SIMPLIFY_RESULT.with(|cell| cell.borrow().clone());
                    if let Some(first) = &result {
                        simplify_stable &= first == &execution.result && simplify_result == current;
                    } else {
                        result = Some(execution.result);
                        simplify_result = current;
                    }
                }
            }
            Err(message) => {
                error = Some(message);
                break;
            }
        }
    }
    let fingerprint = FINGERPRINT.with(|cell| cell.borrow().clone());
    json!({
        "floor_instructions": floor,
        "instructions": instructions,
        "wall_nanoseconds": wall,
        "result": result,
        "fingerprint": fingerprint,
        "simplify": simplify_result,
        "simplify_stable": simplify.then_some(simplify_stable),
        "error": error,
    })
}

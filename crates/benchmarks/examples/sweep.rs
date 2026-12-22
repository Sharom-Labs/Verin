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
//! form (unless `"print": false`), and the fingerprint. On macOS the
//! executable is paged in before measurement, even for cold operations.
//! `VERIN_SWEEP_SKIP_PRELOAD=1` also counts cold executable page faults.

use std::cell::RefCell;

use serde_json::{Value, json};
use verin::*;
use verin_benchmarks::session::{self, Session};

#[path = "sweep/numeric_solution.rs"]
mod numeric_solution;
#[path = "sweep/rational_point.rs"]
mod rational_point;
#[path = "sweep/real_solution.rs"]
mod real_solution;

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
            let text = entry
                .as_str()
                .ok_or_else(|| invalid("matrix entries must be text"))?;
            parsed.push(parse(ctx, text)?);
        }
        built.push(parsed);
    }
    ctx.matrix(&built, MatrixOptions::default())
}

fn symbols(ctx: &Ctx<'_>, names: &[String]) -> Result<Vec<Expr>, Error> {
    names
        .iter()
        .map(
            |name| match ctx.existing_symbol(name, &Default::default()) {
                Some(symbol) => Ok(symbol),
                None => ctx.symbol(name, SymbolOptions::default()),
            },
        )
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

fn declare_domains(ctx: &Ctx<'_>, request: &Value) -> Result<(), Error> {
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
    Ok(())
}

fn run(session: &Session<'_, '_>, request: &Value) -> Result<Vec<Expr>, Error> {
    let Some(nested) = request["nested"].as_array() else {
        return run_request(session, request, &[], true);
    };
    let ctx = session.ctx();
    declare_domains(ctx, request)?;
    session.measure(|| {
        let mut values = Vec::with_capacity(nested.len());
        for (index, step) in nested.iter().enumerate() {
            let name = field(step, "bind")?;
            if name != format!("vcnested{index}") {
                return Err(invalid("invalid nested result name"));
            }
            let result = run_request(session, step, &values, false)?;
            let [value] = result.as_slice() else {
                return Err(invalid("a nested call must return one expression"));
            };
            values.push((ctx.symbol(&name, SymbolOptions::default())?, *value));
        }
        run_request(session, request, &values, false)
    })
}

fn measure_if<R>(session: &Session<'_, '_>, measured: bool, body: impl FnOnce() -> R) -> R {
    if measured {
        session.measure(body)
    } else {
        body()
    }
}

fn run_request(
    session: &Session<'_, '_>,
    request: &Value,
    replacements: &[(Expr, Expr)],
    measure_only_operation: bool,
) -> Result<Vec<Expr>, Error> {
    let ctx = session.ctx();
    if let Some(seconds) = request.get("call_timeout").and_then(Value::as_f64) {
        let duration = std::time::Duration::try_from_secs_f64(seconds)
            .map_err(|_| invalid("call_timeout must be a finite positive time"))?;
        return ctx.with_time_budget(duration, |ctx| {
            run_request_with_ctx(ctx, session, request, replacements, measure_only_operation)
        });
    }
    run_request_with_ctx(ctx, session, request, replacements, measure_only_operation)
}

fn run_request_with_ctx(
    ctx: &Ctx<'_>,
    session: &Session<'_, '_>,
    request: &Value,
    replacements: &[(Expr, Expr)],
    measure_only_operation: bool,
) -> Result<Vec<Expr>, Error> {
    macro_rules! measure {
        ($f:expr) => {
            measure_if(session, measure_only_operation, $f)
        };
    }
    let bind = |e| {
        if replacements.is_empty() {
            Ok(e)
        } else {
            ctx.substitute(e, replacements, SubstituteOptions::default())
        }
    };
    let parse = |ctx, text: &str| bind(self::parse(ctx, text)?);
    let matrix = |ctx, request, key| bind(self::matrix(ctx, request, key)?);
    let operation = field(request, "operation")?;
    declare_domains(ctx, request)?;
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
                return measure!(|| Ok(vec![approximate(e)?]));
            }
            let a = matrix(ctx, request, "matrix")?;
            if operation == "numeric_determinant" {
                return measure!(|| {
                    let value = ctx.force(ctx.determinant(a, DeterminantOptions::default())?)?;
                    Ok(vec![approximate(value)?])
                });
            }
            if operation == "numeric_eigenvalues" {
                // The scaling workload uses real symmetric exact matrices.
                // This is an exact characteristic polynomial + isolation
                // pipeline, not an approximate matrix eigensolver.
                let x = ctx.symbol("x", SymbolOptions::default())?;
                return measure!(|| {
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
            measure!(|| {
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
            measure!(|| one(ctx.expand(e, ExpandOptions::default())?))
        }
        "multiply_expand" => {
            let (f, g) = (first()?, expressions[1]);
            measure!(|| one(ctx.expand(ctx.multiply(f, g)?, ExpandOptions::default())?))
        }
        "factor" => {
            let e = first()?;
            measure!(|| one(ctx.factor(e, FactorOptions::default())?))
        }
        "apart" => {
            let e = first()?;
            let x = variable()?;
            measure!(|| one(ctx.apart(e, x, ApartOptions::default())?))
        }
        "gcd" => {
            let (f, g) = (first()?, expressions[1]);
            measure!(|| one(ctx.gcd(f, g, GcdOptions::default())?))
        }
        "resultant" => {
            let (f, g) = (first()?, expressions[1]);
            let x = variable()?;
            measure!(|| one(ctx.resultant(f, g, x, ResultantOptions::default())?))
        }
        "discriminant" => {
            let f = first()?;
            let x = variable()?;
            measure!(|| one(ctx.discriminant(f, x, DiscriminantOptions::default())?))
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
            measure!(|| ctx.groebner_basis(&expressions, &variables, options))
        }
        "determinant" => {
            let m = matrix(ctx, request, "matrix")?;
            measure!(|| one(ctx.determinant(m, DeterminantOptions::default())?))
        }
        "inverse" => {
            let m = matrix(ctx, request, "matrix")?;
            measure!(|| one(ctx.inverse(m, InverseOptions::default())?))
        }
        "simplify" | "refine" => {
            let e = first()?;
            let assumption = optional("assumption")?;
            if operation == "refine" {
                return measure!(|| match assumption {
                    Some(g) => one(ctx.assume(
                        e,
                        g,
                        AssumeOptions {
                            refine: true,
                            ..Default::default()
                        },
                    )?),
                    None => one(e),
                });
            }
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
            measure!(|| {
                let e = match assumption {
                    Some(g) => ctx.force(ctx.assume(
                        e,
                        g,
                        AssumeOptions {
                            refine: true,
                            ..Default::default()
                        },
                    )?)?,
                    None => e,
                };
                one(ctx.simplify(e, options)?)
            })
        }
        "together" => {
            let e = first()?;
            measure!(|| one(ctx.together(e, TogetherOptions::default())?))
        }
        "cancel" => {
            let e = first()?;
            measure!(|| one(ctx.cancel(e, CancelOptions::default())?))
        }
        "linear_solve" => {
            let m = matrix(ctx, request, "matrix")?;
            let rhs = matrix(ctx, request, "right_side")?;
            measure!(|| one(ctx.linear_solve(m, rhs, LinearSolveOptions::default())?))
        }
        "matrix_rank" => {
            let m = matrix(ctx, request, "matrix")?;
            let rank = measure!(|| ctx.rank(m, RankOptions::default()))?;
            Ok(vec![rank])
        }
        "null_space" => {
            let m = matrix(ctx, request, "matrix")?;
            measure!(|| {
                let space = ctx.null_space(m, NullSpaceOptions::default())?;
                ctx.basis(space, Default::default())
            })
        }
        "matrix_spectrum" => {
            let m = matrix(ctx, request, "matrix")?;
            let n = Integer::from_u64(request["matrix"].as_array().map_or(0, Vec::len) as u64);
            measure!(|| {
                let spectrum = ctx.eigenvalues(m, EigenvaluesOptions::default())?;
                ctx.sequence_prefix(spectrum, &n, SequencePrefixOptions::default())
            })
        }
        "characteristic_polynomial" => {
            let m = matrix(ctx, request, "matrix")?;
            let x = variable()?;
            measure!(|| one(ctx.characteristic_polynomial(
                m,
                x,
                CharacteristicPolynomialOptions::default()
            )?))
        }
        "matrix_decomposition" => {
            let m = matrix(ctx, request, "matrix")?;
            let (kind, letters): (_, &[&str]) = match request["kind"].as_str() {
                Some("hessenberg") => (DecompositionKind::Hessenberg, &["Q", "H"]),
                Some("schur") => (DecompositionKind::Schur, &["Q", "T"]),
                Some("svd") => (DecompositionKind::Svd, &["U", "S", "V"]),
                Some("polar") => (DecompositionKind::Polar, &["U", "P"]),
                _ => return Err(invalid("unknown exact matrix decomposition")),
            };
            measure!(|| {
                let result = ctx.decomposition(m, kind, DecompositionOptions::default())?;
                letters
                    .iter()
                    .map(|name| {
                        ctx.decomposition_factor(
                            result,
                            name,
                            DecompositionFactorOptions::default(),
                        )
                    })
                    .collect()
            })
        }
        "derivative" => {
            first()?;
            let order = |value: &Value| {
                value
                    .as_u64()
                    .map(Integer::from_u64)
                    .ok_or_else(|| invalid("derivative orders must be nonnegative integers"))
            };
            if let ([e], [x], None) = (
                expressions.as_slice(),
                variables.as_slice(),
                request.get("derivative_orders"),
            ) {
                let options = DerivativeOptions {
                    order: order(&request["derivative_order"])?,
                    ..Default::default()
                };
                return measure!(|| one(ctx.derivative(*e, *x, options)?));
            }
            let orders = match request.get("derivative_orders") {
                Some(Value::Array(orders)) => orders.iter().map(order).collect::<Result<_, _>>()?,
                Some(_) => return Err(invalid("derivative_orders must be an array")),
                None => vec![order(&request["derivative_order"])?],
            };
            if orders.is_empty() || orders.len() != variables.len() {
                return Err(invalid("each derivative variable needs one order"));
            }
            measure!(|| {
                expressions
                    .iter()
                    .map(|&initial| {
                        variables
                            .iter()
                            .zip(&orders)
                            .try_fold(initial, |value, (&x, order)| {
                                ctx.force(ctx.derivative(
                                    value,
                                    x,
                                    DerivativeOptions {
                                        order: order.clone(),
                                        ..Default::default()
                                    },
                                )?)
                            })
                    })
                    .collect()
            })
        }
        "jacobian" => {
            let column = matrix(ctx, request, "matrix")?;
            measure!(|| one(ctx.jacobian(column, &variables, JacobianOptions::default())?))
        }
        "sum" | "product" => {
            let (e, x) = (first()?, variable()?);
            let bounds = (
                optional("lower")?.ok_or_else(|| invalid("sum needs a lower endpoint"))?,
                optional("upper")?.ok_or_else(|| invalid("sum needs an upper endpoint"))?,
            );
            measure!(|| {
                if operation == "sum" {
                    one(ctx.sum(e, x, bounds, SumOptions::default())?)
                } else {
                    one(ctx.product(e, x, bounds, ProductOptions::default())?)
                }
            })
        }
        "integrate" => {
            let (e, x) = (first()?, variable()?);
            let over = match (optional("lower")?, optional("upper")?) {
                (None, None) => None,
                (Some(lo), Some(hi)) => Some((lo, hi).into_value()),
                _ => return Err(invalid("definite integration needs both endpoints")),
            };
            measure!(|| {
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
            let mut parts = expressions
                .iter()
                .map(|&e| ctx.construct_builtin(BuiltinFunction::Equal, &[e, zero]))
                .collect::<Result<Vec<_>, _>>()?;
            if let Some(restrictions) = request.get("restrictions") {
                let restrictions = restrictions
                    .as_array()
                    .ok_or_else(|| invalid("restrictions must be an array of predicates"))?;
                for predicate in restrictions {
                    let text = predicate
                        .as_str()
                        .ok_or_else(|| invalid("a restriction must be a predicate in text form"))?;
                    parts.push(parse(ctx, text)?);
                }
            }
            let system = ctx.construct_builtin(BuiltinFunction::And, &parts)?;
            measure!(|| one(ctx.solve(system, &variables, SolveOptions::default())?))
        }
        "series" => {
            let (e, x) = (first()?, variable()?);
            let options = SeriesExpansionOptions {
                at: optional("at")?,
                up_to: optional("up_to")?,
                ..Default::default()
            };
            measure!(|| one(ctx.series_expansion(e, x, options)?))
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
            measure!(|| one(ctx.limit(e, x, options)?))
        }
        // Not a measurement: the inputs in code form, for translating
        // Verin's one-line results into Wolfram Language.
        "code" => measure!(|| Ok(expressions.clone())),
        "small_calls" => {
            if !measure_only_operation {
                return Err(invalid("small_calls cannot be nested"));
            }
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
        if request["series_cutoff"].as_bool() == Some(true) {
            let series = results[0];
            results[0] = ctx.without_big_o(series, WithoutBigOOptions::default())?;
            results.push(ctx.up_to(series, UpToOptions::default())?);
        } else {
            for result in &mut results {
                *result = ctx.without_big_o(*result, WithoutBigOOptions::default())?;
            }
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
    let printed = if print
        && request["numeric_solution_points"].as_bool() == Some(true)
        && request["operation"].as_str() == Some("solve")
        && let [solution] = results.as_slice()
        && let Some(points) =
            numeric_solution::enclose(ctx, *solution, texts(&request, "variables").len())?
    {
        json!({"numeric_solution": points}).to_string()
    } else if print
        && request["real_solution_predicate"].as_bool() == Some(true)
        && request["operation"].as_str() == Some("solve")
        && let [solution] = results.as_slice()
        && let [variable] = texts(&request, "variables").as_slice()
        && request["symbol_domains"][variable].as_str() == Some("Reals")
        && let Some(test) = real_solution::predicate(ctx, *solution, parse(ctx, variable)?)?
    {
        json!({"real_solution": code(ctx, test)?}).to_string()
    } else if print
        && request["reduce_case_predicate"].as_bool() == Some(true)
        && request["operation"].as_str() == Some("solve")
        && let [solution] = results.as_slice()
        && let Some((test, coverage)) = real_solution::case_predicate(
            ctx,
            *solution,
            &symbols(ctx, &texts(&request, "variables"))?,
        )?
    {
        json!({"case_solution": code(ctx, test)?, "case_coverage": code(ctx, coverage)?})
            .to_string()
    } else if print
        && request["solution_conditions"].as_bool() == Some(true)
        && request["operation"].as_str() == Some("linear_solve")
        && let [solution] = results.as_slice()
    {
        let (value, conditions) = match ctx.view(*solution)? {
            NodeView::Guarded { value, conditions } => (value, conditions),
            _ => (*solution, &[][..]),
        };
        let nonzeros = conditions
            .iter()
            .map(|&condition| match ctx.view(condition)? {
                NodeView::Call {
                    function,
                    arguments: [left, right],
                } if function == BuiltinFunction::NotEqual.id() => {
                    Ok(Some([code(ctx, *left)?, code(ctx, *right)?]))
                }
                _ => Ok(None),
            })
            .collect::<Result<Vec<_>, Error>>()?;
        json!({"matrix": code(ctx, value)?, "nonzeros": nonzeros}).to_string()
    } else if print {
        let values = results
            .iter()
            .map(|&e| code(ctx, e))
            .collect::<Result<Vec<_>, _>>()?;
        if request["list_result"].as_bool() == Some(true) {
            format!("[{}]", values.join(", "))
        } else {
            values.join("; ")
        }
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
    if std::env::var_os("VERIN_SWEEP_SKIP_PRELOAD").is_none() {
        verin_test_counters::load_executable_pages();
    }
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

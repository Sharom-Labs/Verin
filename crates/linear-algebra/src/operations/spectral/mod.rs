//! Dispatch for rational matrix spectra and decompositions.

mod blocks;
mod core;
mod minimal;
mod order;
pub(super) mod parameters;
pub(super) mod schur;
pub(super) mod singular;

use std::sync::{Arc, LazyLock, Mutex};

use verin_core_functions::border::keeping;
use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, Facts, Integer, NodeView, PendingSpec, Rational,
    Settings, Truth, Value,
};

use self::core::{Spectrum, evaluate};
use self::order::{Key, Order};
use crate::matrix::{self, split_guards, with_guards};
use crate::operations::{invalid, not_square, rational_matrix};

const SPECTRUM: &str = "eigenvalues";
const SPECTRUM_STOP: &str = "matrix spectrum memo";
// This catalog is exact and independent of presentation settings.
static EXACT_SETTINGS: LazyLock<Arc<Settings>> = LazyLock::new(|| Arc::new(Settings::default()));

fn operation(ctx: &Ctx<'_>, name: &str) -> Result<verin_kernel::OperationId, Error> {
    ctx.operation(name)
        .ok_or_else(|| internal("missing spectral dispatch"))
}

fn internal(message: &str) -> Error {
    Error::new(ErrorKind::Internal, message)
}

fn source(ctx: &Ctx<'_>, name: &str, args: &[Value]) -> Result<(Expr, Vec<Expr>), Error> {
    let Some(Value::Expr(matrix)) = args.first() else {
        return Err(invalid("matrix", "expected a matrix"));
    };
    let (value, guards) = split_guards(ctx, ctx.force(*matrix)?)?;
    let rows = matrix::explicit_rows(ctx, name, value)?;
    let width = rows.columns;
    if rows.len() != width {
        return Err(not_square(
            name,
            &matrix::Dense {
                rows: rows.len(),
                columns: width,
                entries: Vec::new(),
            },
        ));
    }
    Ok((value, guards))
}

fn pending(
    ctx: &Ctx<'_>,
    operation_name: &str,
    args: Vec<Value>,
    stop: &'static str,
) -> Result<Expr, Error> {
    ctx.unbounded_pending(
        PendingSpec {
            operation: operation(ctx, operation_name)?,
            arguments: args,
            settings: ctx.settings().clone(),
            facts: Facts::default(),
        },
        stop,
    )
}

enum Catalog {
    Rational(Spectrum),
    Symbolic(Vec<Expr>),
}

/// The memo's owner is the interned matrix, not the ordinary evictable
/// result cache and not a particular ordered or filtered spectrum view.
#[derive(Default)]
struct SpectrumMemo(Mutex<Option<Arc<Catalog>>>);

impl SpectrumMemo {
    fn get(&self, compute: impl FnOnce() -> Result<Catalog, Error>) -> Result<Arc<Catalog>, Error> {
        if let Some(existing) = self.0.lock().unwrap_or_else(|e| e.into_inner()).as_ref() {
            return Ok(Arc::clone(existing));
        }
        // Don't hold the lock during an interruptible computation, and
        // never memoize an interrupted or incomplete result.
        let value = Arc::new(compute()?);
        let mut memo = self.0.lock().unwrap_or_else(|e| e.into_inner());
        Ok(Arc::clone(memo.get_or_insert(value)))
    }
}

fn catalog_of(ctx: &Ctx<'_>, dense: &matrix::Dense) -> Result<Catalog, Error> {
    if let Some(matrix) = rational_matrix(ctx, dense)? {
        Spectrum::new(ctx, matrix).map(Catalog::Rational)
    } else {
        parameters::roots(ctx, dense).map(Catalog::Symbolic)
    }
}

fn remember_catalog<T>(
    ctx: &Ctx<'_>,
    source: Expr,
    compute: impl FnOnce(&Ctx<'_>) -> Result<Catalog, Error>,
    body: impl FnOnce(&Ctx<'_>, &Catalog) -> Result<T, Error>,
) -> Result<T, Error> {
    let operation = operation(ctx, SPECTRUM)?;
    let memo = ctx.unbounded_pending(
        PendingSpec {
            operation,
            arguments: vec![Value::Expr(source)],
            settings: Arc::clone(&EXACT_SETTINGS),
            facts: Facts::default(),
        },
        SPECTRUM_STOP,
    )?;
    ctx.with_unbounded::<SpectrumMemo, _>(memo, operation, |ctx, _, state| {
        let catalog = state.get(|| compute(ctx))?;
        body(ctx, &catalog)
    })?
    .ok_or_else(|| internal("missing matrix spectrum memo"))
}

fn remembered_symbolic_roots(ctx: &Ctx<'_>, source: Expr) -> Result<Option<Vec<Expr>>, Error> {
    let Some(memo) = ctx.existing_unbounded_state::<SpectrumMemo>(
        operation(ctx, SPECTRUM)?,
        &[Value::Expr(source)],
        &EXACT_SETTINGS,
        SPECTRUM_STOP,
    )?
    else {
        return Ok(None);
    };
    let catalog = memo.0.lock().unwrap_or_else(|e| e.into_inner());
    Ok(match catalog.as_deref() {
        Some(Catalog::Symbolic(roots)) => Some(roots.clone()),
        _ => None,
    })
}

fn with_catalog<T>(
    ctx: &Ctx<'_>,
    source: Expr,
    name: &str,
    body: impl FnOnce(&Ctx<'_>, &Catalog) -> Result<T, Error>,
) -> Result<T, Error> {
    remember_catalog(
        ctx,
        source,
        |ctx| catalog_of(ctx, &matrix::read_dense(ctx, name, source)?),
        body,
    )
}

fn with_spectrum<T>(
    ctx: &Ctx<'_>,
    source: Expr,
    name: &str,
    body: impl FnOnce(&Ctx<'_>, &Spectrum) -> Result<T, Error>,
) -> Result<T, Error> {
    let unsupported = || {
        invalid(
            "matrix",
            "this spectral operation currently needs exact rational entries",
        )
    };
    remember_catalog(
        ctx,
        source,
        |ctx| {
            let dense = matrix::read_dense(ctx, name, source)?;
            let matrix = rational_matrix(ctx, &dense)?.ok_or_else(unsupported)?;
            Spectrum::new(ctx, matrix).map(Catalog::Rational)
        },
        |ctx, catalog| match catalog {
            Catalog::Rational(spectrum) => body(ctx, spectrum),
            Catalog::Symbolic(_) => Err(unsupported()),
        },
    )
}

fn eigenvalue_prefix(
    ctx: &Ctx<'_>,
    matrix: Expr,
    order: Order,
    take: usize,
) -> Result<Vec<Expr>, Error> {
    with_catalog(ctx, matrix, SPECTRUM, |ctx, catalog| match catalog {
        Catalog::Rational(spectrum) => order.prefix(ctx, spectrum, take),
        Catalog::Symbolic(roots) => {
            let dense = matrix::read_dense(ctx, SPECTRUM, matrix)?;
            let entries = [Value::List(
                dense.entries.iter().map(|&e| Value::Expr(e)).collect(),
            )];
            order
                .symbolic_prefix(ctx, roots, take)?
                .into_iter()
                .map(|root| {
                    // An eigenvalue needs every entry, also one it doesn't show.
                    let value = keeping(ctx, &entries, |ctx, input| input.attach(ctx, root))?;
                    super::expression(SPECTRUM, &[value], 0)
                })
                .collect()
        }
    })
}

pub(super) fn spectral_norm(
    ctx: &Ctx<'_>,
    matrix: &crate::exact::rational::RationalMatrix,
) -> Result<Expr, Error> {
    let transposed = singular::transpose(matrix);
    let gram = if matrix.rows >= matrix.columns {
        transposed.multiply(matrix, ctx.run())?
    } else {
        matrix.multiply(&transposed, ctx.run())?
    };
    let spectrum = Spectrum::new(ctx, gram)?;
    let order = Order {
        key: Key::Value,
        descending: true,
        real_only: true,
        within: None,
    };
    let values = order.prefix(ctx, &spectrum, 1)?;
    let Some(&greatest) = values.first() else {
        return Err(internal("a nonempty Gram matrix has no real eigenvalues"));
    };
    singular::root(ctx, greatest)
}

/// For each rational irreducible characteristic factor, its exponent in
/// the minimal polynomial is the size of the largest Jordan block at a
/// root. Compute that size in the residue field, without any embeddings.
pub(crate) fn minimal_polynomial(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let name = "minimal_polynomial";
    let (matrix, mut guards) = source(ctx, name, args)?;
    let variable = super::expression(name, args, 1)?;
    let rows = matrix::explicit_rows(ctx, name, matrix)?;
    let symbolic = if let Some(polynomial) = minimal::small_symbolic(ctx, &rows, variable, &guards)?
    {
        Some((polynomial, matrix::read_dense(ctx, name, matrix)?))
    } else if (3..=8).contains(&rows.len()) {
        let dense = matrix::read_dense(ctx, name, matrix)?;
        minimal::square_relation_minimal(ctx, &dense, variable, &guards)?
            .map(|polynomial| (polynomial, dense))
    } else {
        None
    };
    if let Some((polynomial, dense)) = symbolic {
        guards.extend(verin_core_functions::generator_guards(
            ctx,
            &dense.entries,
            &[polynomial],
        )?);
        return Ok(Value::Expr(with_guards(ctx, polynomial, &guards)?));
    }
    let polynomial = rational_minimal_polynomial(ctx, matrix)?;
    let mut terms = Vec::new();
    for (power, coefficient) in polynomial.coefficients().iter().enumerate() {
        if coefficient.is_zero() {
            continue;
        }
        let coefficient = super::rational_expression(ctx, coefficient)?;
        terms.push(match power {
            0 => coefficient,
            1 => ctx.multiply(coefficient, variable)?,
            _ => {
                let power = ctx.integer(Integer::from_u64(power as u64))?;
                ctx.multiply(coefficient, ctx.power(variable, power)?)?
            }
        });
    }
    let result = crate::symbolic::sum(ctx, &terms)?;
    Ok(Value::Expr(with_guards(ctx, result, &guards)?))
}

/// The monic minimal polynomial over the rationals. Extending the field
/// in characteristic zero does not change the first dependence of the powers.
pub(crate) fn rational_minimal_polynomial(
    ctx: &Ctx<'_>,
    matrix: Expr,
) -> Result<verin_polynomials::RationalPolynomial, Error> {
    use verin_polynomials::RationalPolynomial;

    with_spectrum(ctx, matrix, "minimal_polynomial", |ctx, spectrum| {
        let run = ctx.run();
        let mut result = RationalPolynomial::constant(Rational::ONE);
        for factor in &spectrum.factors {
            let exponent = if factor.multiplicity == 1 {
                1
            } else {
                factor
                    .chains(ctx, &spectrum.matrix, true)?
                    .iter()
                    .map(Vec::len)
                    .max()
                    .ok_or_else(|| internal("characteristic factor has no Jordan block"))?
            };
            let polynomial = RationalPolynomial::from_integer_polynomial(&factor.polynomial);
            let leading = polynomial.coefficient(factor.degree());
            let monic = polynomial.scale(&leading.reciprocal()?, run)?;
            for _ in 0..exponent {
                result = result.multiply(&monic, run)?;
            }
        }
        Ok(result)
    })
}

pub(crate) fn eigenvalues(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    source(ctx, SPECTRUM, args)?;
    Order::parse(ctx, &args[1..])?;
    Ok(Value::Expr(pending(
        ctx,
        SPECTRUM,
        args.to_vec(),
        "sequence indexing",
    )?))
}

#[derive(Default)]
struct ViewMemo {
    prefix: Mutex<Option<(usize, Vec<Expr>)>>,
}

fn prefix(ctx: &Ctx<'_>, view: Expr, take: usize) -> Result<Vec<Expr>, Error> {
    ctx.with_unbounded::<ViewMemo, _>(view, operation(ctx, SPECTRUM)?, |ctx, spec, state| {
        if !ctx.recording() {
            let cache = state.prefix.lock().unwrap_or_else(|e| e.into_inner());
            if let Some((previous, values)) = cache.as_ref()
                && (*previous >= take || *previous > values.len())
            {
                return Ok(values.iter().take(take).copied().collect());
            }
        }
        let (matrix, guards) = source(ctx, SPECTRUM, &spec.arguments)?;
        let order = Order::parse(ctx, &spec.arguments[1..])?;
        if take == 0 {
            return Ok(Vec::new());
        }
        // A score order already compares every distinct candidate. Keep
        // that complete ordering instead of sorting it again on each index.
        let computed = if order.key == Key::Value {
            take
        } else {
            usize::MAX
        };
        let values = eigenvalue_prefix(ctx, matrix, order, computed)?;
        let mut values: Vec<_> = values
            .into_iter()
            .map(|e| with_guards(ctx, e, &guards))
            .collect::<Result<_, _>>()?;
        if !ctx.recording() {
            let mut cache = state.prefix.lock().unwrap_or_else(|e| e.into_inner());
            if cache
                .as_ref()
                .is_none_or(|(previous, _)| *previous < computed)
            {
                *cache = Some((computed, values.clone()));
            }
        }
        values.truncate(take);
        Ok(values)
    })?
    .ok_or_else(|| invalid("sequence", "expected an eigenvalue sequence"))
}

fn length(ctx: &Ctx<'_>, sequence: Expr) -> Result<usize, Error> {
    if let Some(length) =
        ctx.with_unbounded::<ViewMemo, _>(sequence, operation(ctx, SPECTRUM)?, |ctx, spec, _| {
            let (matrix, _) = source(ctx, SPECTRUM, &spec.arguments)?;
            let order = Order::parse(ctx, &spec.arguments[1..])?;
            with_catalog(ctx, matrix, SPECTRUM, |ctx, catalog| match catalog {
                Catalog::Rational(spectrum) => order.length(ctx, spectrum),
                Catalog::Symbolic(roots) => Ok(order.symbolic_filter(ctx, roots)?.len()),
            })
        })?
    {
        return Ok(length);
    }
    // Only a finite, materialized tuple or a provider with an exact size
    // can answer len(). Never enumerate an unbounded stream to find its end.
    let (items, _) = sequence_fields(ctx, sequence)?;
    Ok(items.len())
}

pub(crate) fn is_diagonalizable(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let name = "is_diagonalizable";
    let (matrix, guards) = source(ctx, name, args)?;
    let dense = matrix::read_dense(ctx, name, matrix)?;
    if !guards.is_empty() {
        return Ok(Value::Truth(Truth::Unknown));
    }
    if rational_matrix(ctx, &dense)?.is_none() {
        let mut truth = parameters::diagonalizable(ctx, &dense)?;
        if truth == Truth::Unknown {
            truth = blocks::diagonalizable(ctx, &dense)?;
        }
        if truth == Truth::Unknown {
            truth = parameters::square_relation_diagonalizable(ctx, &dense)?;
        }
        return Ok(Value::Truth(truth));
    }
    with_spectrum(ctx, matrix, name, |ctx, spectrum| {
        for factor in &spectrum.factors {
            if factor.multiplicity > 1
                && factor.chains(ctx, &spectrum.matrix, false)?.len() != factor.multiplicity
            {
                return Ok(Value::Truth(Truth::False));
            }
        }
        Ok(Value::Truth(Truth::True))
    })
}

pub(crate) fn eigenvectors(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let name = "eigenvectors";
    let (matrix, guards) = source(ctx, name, args)?;
    let dense = matrix::read_dense(ctx, name, matrix)?;
    if !dense.entries.iter().all(|&e| {
        matches!(
            ctx.view(e),
            Ok(NodeView::Integer(_) | NodeView::Rational(_))
        )
    }) {
        return super::parameter_cases::defer(ctx, name, args).map(Value::Expr);
    }
    with_spectrum(ctx, matrix, name, |ctx, spectrum| {
        let mut results = Vec::new();
        for factor in &spectrum.factors {
            let chains = factor.chains(ctx, &spectrum.matrix, false)?;
            for index in 0..factor.degree() {
                let lambda = factor.eigenvalue(ctx, index)?;
                let basis: Vec<_> = chains
                    .iter()
                    .map(|chain| {
                        let entries = chain[0]
                            .iter()
                            .map(|e| evaluate(ctx, e, lambda))
                            .collect::<Result<Vec<_>, _>>()?;
                        crate::geometry::vector(ctx, &entries)
                    })
                    .collect::<Result<_, Error>>()?;
                results.push(eigenspace(
                    ctx,
                    matrix,
                    lambda,
                    factor.multiplicity,
                    &basis,
                )?);
            }
        }
        with_guards(ctx, sequence(ctx, &results)?, &guards).map(Value::Expr)
    })
}

fn eigenspace(
    ctx: &Ctx<'_>,
    matrix: Expr,
    root: Expr,
    multiplicity: usize,
    basis: &[Expr],
) -> Result<Expr, Error> {
    let multiplicity = ctx.integer(Integer::from_u64(multiplicity as u64))?;
    let basis = ctx.construct_builtin(BuiltinFunction::Tuple, basis)?;
    ctx.construct(
        result_head(ctx, "eigenspace")?,
        &[root, multiplicity, basis, matrix],
    )
}

fn sequence(ctx: &Ctx<'_>, entries: &[Expr]) -> Result<Expr, Error> {
    ctx.construct(
        result_head(ctx, "math_sequence")?,
        &[ctx.construct_builtin(BuiltinFunction::Tuple, entries)?],
    )
}

pub(super) fn real_domain(ctx: &Ctx<'_>, over: &Value) -> Result<bool, Error> {
    let options = [
        over.clone(),
        Value::Nothing,
        Value::Nothing,
        Value::Nothing,
        Value::Nothing,
    ];
    Ok(Order::parse(ctx, &options)?.real_only)
}

pub(super) fn decompose(
    ctx: &Ctx<'_>,
    matrix: &Value,
    over: &Value,
    jordan: bool,
) -> Result<Value, Error> {
    let name = "decomposition";
    let (matrix, guards) = source(ctx, name, std::slice::from_ref(matrix))?;
    let order = Order::parse(
        ctx,
        &[
            over.clone(),
            Value::Nothing,
            Value::Nothing,
            Value::Nothing,
            Value::Nothing,
        ],
    )?;
    with_spectrum(ctx, matrix, name, |ctx, spectrum| {
        let n = spectrum.matrix.rows;
        let zero = ctx.integer(Integer::ZERO)?;
        let one = ctx.integer(Integer::ONE)?;
        let mut change_of_basis = vec![zero; n * n];
        let mut normal = vec![zero; n * n];
        let mut column = 0;
        for factor in &spectrum.factors {
            if order.real_only
                && verin_algebraic_numbers::real_embedding_count(ctx, &factor.polynomial)?
                    != factor.degree()
            {
                let kind = if jordan {
                    ErrorKind::Undefined { condition: None }
                } else {
                    ErrorKind::NotDiagonalizable
                };
                return Err(Error::new(
                    kind,
                    "the matrix has non-real eigenvalues; use over=Complexes",
                ));
            }
            let chains = factor.chains(ctx, &spectrum.matrix, jordan)?;
            if !jordan && chains.len() != factor.multiplicity {
                return Err(Error::new(
                    ErrorKind::NotDiagonalizable,
                    "the matrix has fewer independent eigenvectors than its dimension; use decomposition(\"jordan\")",
                ));
            }
            for index in 0..factor.degree() {
                let lambda = factor.eigenvalue(ctx, index)?;
                for chain in &chains {
                    for (offset, vector) in chain.iter().enumerate() {
                        ctx.run().check()?;
                        if column >= n {
                            return Err(internal("too many spectral basis columns"));
                        }
                        normal[column * n + column] = lambda;
                        if offset > 0 {
                            normal[(column - 1) * n + column] = one;
                        }
                        for (row, entry) in vector.iter().enumerate() {
                            change_of_basis[row * n + column] = evaluate(ctx, entry, lambda)?;
                        }
                        column += 1;
                    }
                }
            }
        }
        if column != n {
            return Err(internal("incomplete spectral basis"));
        }
        let basis = matrix::build(ctx, n, n, &change_of_basis)?;
        let normal = matrix::build(ctx, n, n, &normal)?;
        let head = result_head(
            ctx,
            if jordan {
                "jordan_decomposition"
            } else {
                "eigen_decomposition"
            },
        )?;
        let result = ctx.construct(head, &[basis, normal])?;
        Ok(Value::Expr(with_guards(ctx, result, &guards)?))
    })
}

fn result_head(ctx: &Ctx<'_>, name: &str) -> Result<verin_kernel::FunctionId, Error> {
    ctx.registry()
        .function(name)
        .ok_or_else(|| internal("missing spectral result function"))
}

pub(super) fn fields<'a>(
    ctx: &Ctx<'a>,
    object: Expr,
    head: &str,
) -> Result<(&'a [Expr], Vec<Expr>), Error> {
    let (object, guards) = split_guards(ctx, object)?;
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(object)?
        && function == result_head(ctx, head)?
    {
        return Ok((arguments, guards));
    }
    Err(invalid(
        "result",
        "expected the matching spectral result type",
    ))
}

use verin_kernel::{StaticNotation as N, StaticNotations};

static ROWS: [N; 20] = [
    N::operation(
        "algebraic_multiplicity",
        |ctx, args| factor_value(ctx, args, "eigenspace", 1),
        0,
    ),
    N::operation(
        "basis",
        |ctx, args| {
            let SpaceFields {
                basis: vectors,
                guards,
                ..
            } = space_fields(ctx, receiver(args)?)?;
            let basis = tuple(ctx, vectors)?
                .iter()
                .map(|&e| {
                    let (value, mut conditions) = split_guards(ctx, e)?;
                    let vector = if crate::geometry::explicit_vector(ctx, value)?.is_some() {
                        value
                    } else {
                        let (_, body) = matrix::strict::explicit(ctx, value)?;
                        let entries = matrix::read_dense(ctx, "basis", body)?.entries;
                        crate::geometry::vector(ctx, &entries)?
                    };
                    conditions.extend_from_slice(&guards);
                    with_guards(ctx, vector, &conditions).map(Value::Expr)
                })
                .collect::<Result<Vec<_>, _>>()?;
            Ok(Value::List(basis))
        },
        1,
    ),
    N::operation("contains", contains_vector, 1),
    N::operation(
        "diagonal_matrix",
        |ctx, args| factor_value(ctx, args, "eigen_decomposition", 1),
        1,
    ),
    N::operation(
        "dimension",
        |ctx, args| {
            let SpaceFields {
                basis: vectors,
                guards,
                ..
            } = space_fields(ctx, receiver(args)?)?;
            let dimension = ctx.integer(Integer::from_u64(tuple(ctx, vectors)?.len() as u64))?;
            Ok(Value::Expr(with_guards(ctx, dimension, &guards)?))
        },
        1,
    ),
    N::head("eigen_decomposition", 2),
    N::head("eigenspace", 4),
    N::operation(
        "eigenvalue",
        |ctx, args| factor_value(ctx, args, "eigenspace", 0),
        0,
    ),
    N::operation("eigenvalues", eigenvalues, 0),
    N::operation(
        "eigenvector_matrix",
        |ctx, args| factor_value(ctx, args, "eigen_decomposition", 0),
        0,
    ),
    N::operation("eigenvectors", eigenvectors, 0),
    N::operation("is_diagonalizable", is_diagonalizable, 0),
    N::operation(
        "jordan.j",
        |ctx, args| factor_value(ctx, args, "jordan_decomposition", 1),
        0,
    ),
    N::operation(
        "jordan.p",
        |ctx, args| factor_value(ctx, args, "jordan_decomposition", 0),
        0,
    ),
    N::head("jordan_decomposition", 2),
    N::head("math_sequence", 1),
    N::operation("maximum", |ctx, args| extreme(ctx, args, true), 1),
    N::operation("minimum", |ctx, args| extreme(ctx, args, false), 1),
    N::operation(
        "sequence.len",
        |ctx, args| {
            let length = length(ctx, receiver(args)?)?;
            Ok(crate::operations::integer_value(length))
        },
        1,
    ),
    N::operation(
        "sequence.prefix",
        |ctx, args| {
            let count = crate::operations::size(args, 1, "count")?;
            values(ctx, receiver(args)?, count)
                .map(|list| Value::List(list.into_iter().map(Value::Expr).collect()))
        },
        1,
    ),
];
pub(crate) const NOTATIONS: StaticNotations = StaticNotations::new(&ROWS);

fn receiver(args: &[Value]) -> Result<Expr, Error> {
    if let Some(Value::Expr(e)) = args.first() {
        return Ok(*e);
    }
    Err(invalid("receiver", "expected an expression receiver"))
}

pub(super) fn tuple<'a>(ctx: &Ctx<'a>, e: Expr) -> Result<&'a [Expr], Error> {
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
        && function == BuiltinFunction::Tuple.id()
    {
        return Ok(arguments);
    }
    Err(invalid("entries", "expected a tuple of spectral entries"))
}

fn factor_value(ctx: &Ctx<'_>, args: &[Value], head: &str, index: usize) -> Result<Value, Error> {
    let (parts, guards) = fields(ctx, receiver(args)?, head)?;
    Ok(Value::Expr(with_guards(ctx, parts[index], &guards)?))
}

fn sequence_fields<'a>(ctx: &Ctx<'a>, e: Expr) -> Result<(&'a [Expr], Vec<Expr>), Error> {
    let (value, guards) = super::parameter_cases::single(ctx, e)?;
    match ctx.view(value)? {
        NodeView::Call {
            function,
            arguments: [items],
        } if Some(function) == ctx.registry().function("math_sequence") => {
            Ok((tuple(ctx, *items)?, guards))
        }
        _ => Err(invalid(
            "sequence",
            "expected a finite mathematical sequence",
        )),
    }
}

fn values(ctx: &Ctx<'_>, sequence: Expr, take: usize) -> Result<Vec<Expr>, Error> {
    if ctx.pending_operation(sequence)? == Some(operation(ctx, SPECTRUM)?) {
        return prefix(ctx, sequence, take);
    }
    let (items, guards) = sequence_fields(ctx, sequence)?;
    items
        .iter()
        .take(take)
        .map(|&e| with_guards(ctx, e, &guards))
        .collect()
}

fn extreme(ctx: &Ctx<'_>, args: &[Value], descending: bool) -> Result<Value, Error> {
    let sequence = receiver(args)?;
    let Some(by) = args.get(1) else {
        return Err(internal("missing sequence extremum order"));
    };
    let value =
        ctx.with_unbounded::<ViewMemo, _>(sequence, operation(ctx, SPECTRUM)?, |ctx, spec, _| {
            let (matrix, guards) = source(ctx, SPECTRUM, &spec.arguments)?;
            let mut options = spec.arguments[1..].to_vec();
            options[1] = by.clone();
            options[2] = Value::Text(
                if descending {
                    "descending"
                } else {
                    "ascending"
                }
                .into(),
            );
            options[3] = Value::Nothing;
            let order = Order::parse(ctx, &options)?;
            eigenvalue_prefix(ctx, matrix, order, 1)?
                .first()
                .map(|&value| with_guards(ctx, value, &guards))
                .transpose()
        })?;
    let value = if let Some(value) = value {
        value
    } else {
        let (parts, guards) = fields(ctx, sequence, "math_sequence")?;
        let order = Order::parse(
            ctx,
            &[
                Value::Nothing,
                by.clone(),
                Value::Text(
                    if descending {
                        "descending"
                    } else {
                        "ascending"
                    }
                    .into(),
                ),
                Value::Nothing,
                Value::Nothing,
            ],
        )?;
        let mut best = None;
        for &item in tuple(ctx, parts[0])? {
            let score = order.score_value(ctx, item)?;
            if match best {
                Some((_, previous)) => order.compare(ctx, score, previous)?.is_lt(),
                None => true,
            } {
                best = Some((item, score));
            }
        }
        best.map(|(item, _)| with_guards(ctx, item, &guards))
            .transpose()?
    };
    value.map(Value::Expr).ok_or_else(|| {
        Error::new(
            ErrorKind::Undefined { condition: None },
            "an empty sequence has no extremum",
        )
    })
}

struct SpaceFields {
    basis: Expr,
    source: Expr,
    eigenvalue: Option<Expr>,
    guards: Vec<Expr>,
    head: Option<&'static str>,
}

fn space_fields(ctx: &Ctx<'_>, e: Expr) -> Result<SpaceFields, Error> {
    if let Some(fields) = super::parameter_cases::subspace_fields(ctx, e)? {
        return Ok(SpaceFields {
            basis: fields.basis,
            source: fields.source,
            eigenvalue: None,
            guards: fields.guards,
            head: Some(fields.head),
        });
    }
    let (parts, guards) = fields(ctx, e, "eigenspace")?;
    Ok(SpaceFields {
        basis: parts[2],
        source: parts[3],
        eigenvalue: Some(parts[0]),
        guards,
        head: None,
    })
}

fn contains_vector(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let SpaceFields {
        basis,
        source,
        eigenvalue,
        guards,
        head,
    } = space_fields(ctx, receiver(args)?)?;
    let Some(Value::Expr(vector)) = args.get(1) else {
        return Err(invalid("vector", "expected a column vector"));
    };
    let (vector, mut vector_guards) = split_guards(ctx, ctx.force(*vector)?)?;
    let column = crate::geometry::vector_column(ctx, vector)?.unwrap_or(vector);
    let (column, component_guards) = split_guards(ctx, column)?;
    vector_guards.extend(component_guards);
    let dense = matrix::read_dense(ctx, "contains", column)?;
    let (source, source_guards) = split_guards(ctx, ctx.force(source)?)?;
    vector_guards.extend(source_guards);
    let (domain, body) = matrix::strict::explicit(ctx, source)?;
    let matrix = matrix::read_dense(ctx, "contains", body)?;
    if let Some(head @ (super::spaces::ROW | super::spaces::COLUMN)) = head {
        vector_guards.extend(guards);
        return super::spaces::contains(
            ctx,
            tuple(ctx, basis)?,
            &matrix,
            &dense,
            head == super::spaces::ROW,
            domain,
            &vector_guards,
        )
        .map(Value::Expr);
    }
    if dense.columns != 1 || dense.rows != matrix.columns {
        return Err(invalid(
            "vector",
            "expected a column vector with the subspace's ambient dimension",
        ));
    }
    let column = if let Some(domain) = domain {
        let Value::Expr(column) = matrix::strict::matrix(ctx, dense, domain, &[])? else {
            return Err(internal(
                "ring column construction did not return an expression",
            ));
        };
        column
    } else {
        column
    };
    let multiply = operation(ctx, "matrix_multiply")?;
    let Value::Expr(left) = ctx.call(multiply, &[Value::Expr(source), Value::Expr(column)])? else {
        return Err(internal(
            "matrix-vector product did not return an expression",
        ));
    };
    let (left, product_guards) = split_guards(ctx, left)?;
    vector_guards.extend(product_guards);
    let (_, left) = matrix::strict::explicit(ctx, left)?;
    let left = matrix::read_dense(ctx, "contains", left)?;
    let right = if let Some(lambda) = eigenvalue {
        let Value::Expr(right) = ctx.call(multiply, &[Value::Expr(lambda), Value::Expr(column)])?
        else {
            return Err(internal(
                "scalar-vector product did not return an expression",
            ));
        };
        let (right, product_guards) = split_guards(ctx, right)?;
        vector_guards.extend(product_guards);
        matrix::read_dense(ctx, "contains", right)?.entries
    } else {
        vec![ctx.integer(Integer::ZERO)?; left.rows]
    };
    let equalities = left
        .entries
        .into_iter()
        .zip(right)
        .map(|(a, b)| ctx.construct_builtin(BuiltinFunction::Equal, &[a, b]))
        .collect::<Result<Vec<_>, _>>()?;
    let condition = ctx.construct_builtin(BuiltinFunction::And, &equalities)?;
    vector_guards.extend(guards);
    Ok(Value::Expr(with_guards(ctx, condition, &vector_guards)?))
}

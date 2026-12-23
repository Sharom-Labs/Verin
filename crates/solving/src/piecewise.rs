//! Solve a distributed piecewise problem on each ordered arm's domain.
//! A restriction on the unknown filters candidates; it isn't a parameter
//! case, and a pole in one arm says nothing about the other arms.

use verin_kernel::{BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, Integer, NodeView, Value};

use crate::equations::Equations;
use crate::operation::Solver;
use crate::{
    build, function, request,
    value::{self, Case},
};

const MAX_ARMS: i64 = 16;
const MAX_CASES: usize = 128;

pub(crate) fn solve(
    solver: &Solver<'_, '_>,
    input: &Equations,
    unknowns: &[Expr],
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    let residual = || function::unsolved(ctx, &input.equations, unknowns);
    let items: Vec<_> = input
        .forms
        .iter()
        .chain(&input.constraints)
        .copied()
        .collect();
    let packed = build::tuple(ctx, &items)?;
    let folded = match build::operation(
        ctx,
        "distribute_piecewise",
        &[
            Value::Expr(packed),
            Value::Integer(Integer::from_i64(MAX_ARMS)),
        ],
    ) {
        Ok(value) if value == packed => return Ok(None),
        Ok(value) => value,
        Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => {
            return value::always(ctx, value::empty_set(ctx)?).map(Some);
        }
        Err(error) => return Err(error),
    };
    let truth = build::truth(ctx, true)?;
    let one = [folded, truth];
    let arms = build::builtin_arguments(ctx, folded, F::Piecewise)?.unwrap_or(&one);
    let mut earlier = Vec::new();
    let mut combined = vec![(truth, Vec::<Expr>::new())];
    for &[arm, test] in arms.as_chunks::<2>().0 {
        ctx.check()?;
        let (tuple, guards) = match ctx.view(arm)? {
            NodeView::Guarded { value, conditions } => (value, conditions),
            _ => (arm, &[][..]),
        };
        let Some(items) = build::builtin_arguments(ctx, tuple, F::Tuple)? else {
            return value::always(ctx, residual()?).map(Some);
        };
        if items.len() != input.forms.len() + input.constraints.len() {
            return Err(crate::internal(
                "a distributed solve arm changed the tuple arity",
            ));
        }
        let (forms, constraints) = items.split_at(input.forms.len());
        let mut constraints = constraints.to_vec();
        constraints.extend_from_slice(guards);
        constraints.extend_from_slice(&earlier);
        constraints.push(polarity(ctx, test, true)?);
        earlier.push(polarity(ctx, test, false)?);

        let fork = solver.for_arm();
        let solved = fork.solve(forms, unknowns, 0).and_then(|cases| {
            // A parameter denominator discovered while solving an arm
            // restricts that arm, not the rest of the ordered value.
            constraints.extend(fork.definedness.take());
            let arm = Equations {
                equations: input.equations.clone(),
                forms: Vec::new(),
                local: Vec::new(),
                magnitudes: Vec::new(),
                constraints,
                guards: Vec::new(),
            };
            let mut next = fork.next_integer_parameter.get();
            let result = request::filter(ctx, &arm, unknowns, cases, &mut next);
            fork.next_integer_parameter.set(next);
            result
        });
        // Fresh interval parameters belong to this solve invocation even
        // when a different arm allocated them.
        solver
            .next_integer_parameter
            .set(fork.next_integer_parameter.get());
        let cases = match solved {
            Ok(cases) => cases,
            Err(error) if matches!(error.kind, ErrorKind::NotPolynomial) => {
                value::always(ctx, residual()?)?
            }
            Err(error) => return Err(error),
        };
        let mut next = Vec::new();
        for (condition, sets) in &combined {
            for case in &cases {
                if let Some(c) = build::conjunction(ctx, &[*condition, case.condition])? {
                    if next.len() == MAX_CASES {
                        return value::always(ctx, residual()?).map(Some);
                    }
                    let mut sets = sets.clone();
                    sets.push(case.set);
                    next.push((c, sets));
                }
            }
        }
        combined = next;
    }
    combined
        .into_iter()
        .map(|(condition, sets)| {
            Ok(Case {
                condition,
                set: value::union(ctx, &sets)?,
            })
        })
        .collect::<Result<Vec<_>, Error>>()
        .map(Some)
}

/// Present the complement of an atomic real cut as a comparison so the
/// sign chart can use it. Keep any other negation as a predicate.
fn polarity(ctx: &Ctx<'_>, test: Expr, positive: bool) -> Result<Expr, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(test)?
    else {
        return if positive {
            Ok(test)
        } else {
            ctx.construct_builtin(F::Not, &[test])
        };
    };
    if function == F::Not.id() {
        return polarity(ctx, arguments[0], !positive);
    }
    if positive && function == F::And.id() {
        let parts = arguments
            .iter()
            .map(|&part| polarity(ctx, part, true))
            .collect::<Result<Vec<_>, _>>()?;
        return ctx.construct_builtin(F::And, &parts);
    }
    if positive {
        return Ok(test);
    }
    for (head, complement) in [
        (F::Equal, F::NotEqual),
        (F::NotEqual, F::Equal),
        (F::Less, F::GreaterOrEqual),
        (F::LessOrEqual, F::Greater),
        (F::Greater, F::LessOrEqual),
        (F::GreaterOrEqual, F::Less),
    ] {
        if function == head.id()
            && let [a, b] = arguments
        {
            use verin_kernel::StandardDomain;
            let real = |e| -> Result<bool, Error> {
                Ok(ctx
                    .facts(e)?
                    .domain
                    .standard
                    .contains(StandardDomain::REALS))
            };
            if real(*a)? && real(*b)? {
                return ctx.construct_builtin(complement, arguments);
            }
        }
    }
    ctx.construct_builtin(F::Not, &[test])
}

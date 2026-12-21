//! Enclose the points of an unguarded, complete finite solution set.
use verin::{
    BuiltinFunction, Ctx, Error, Expr, Integer, NodeView, NumericOperations, NumericOptions,
    SolutionSetOptions, SolvingOperations,
};
use verin_benchmarks::numeric_witness::enclosure_witness;

type Points = Vec<Vec<Vec<[String; 2]>>>;

pub(super) fn enclose(
    ctx: &Ctx<'_>,
    solution: Expr,
    arity: usize,
) -> Result<Option<Points>, Error> {
    if matches!(ctx.view(solution)?, NodeView::Guarded { .. }) {
        return Ok(None);
    }
    let set = ctx.force(ctx.solution_set(solution, SolutionSetOptions::default())?)?;
    let NodeView::Call {
        function,
        arguments: members,
    } = ctx.view(set)?
    else {
        return Ok(None);
    };
    if ctx.registry().function("FiniteSet") != Some(function) {
        return Ok(None);
    }
    let mut points = Vec::with_capacity(members.len());
    for member in members {
        let coordinates = if arity == 1 {
            std::slice::from_ref(member)
        } else {
            let NodeView::Call {
                function,
                arguments,
            } = ctx.view(*member)?
            else {
                return Ok(None);
            };
            if function != BuiltinFunction::Tuple.id() || arguments.len() != arity {
                return Ok(None);
            }
            arguments
        };
        let mut point = Vec::with_capacity(arity);
        for &coordinate in coordinates {
            if matches!(ctx.view(coordinate)?, NodeView::Guarded { .. }) {
                return Ok(None);
            }
            let approximation = ctx.numeric(
                coordinate,
                NumericOptions {
                    digits: Some(Integer::from_u64(40)),
                    ..Default::default()
                },
            )?;
            point.push(enclosure_witness(ctx, approximation)?);
        }
        points.push(point);
    }
    Ok(Some(points))
}

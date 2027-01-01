//! What the methods ask of other areas: integration, solving for an
//! unknown, and simplification. A trait, so that the tests can answer for
//! them and the methods don't depend on how the areas are called.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, Truth, Value};

use crate::build;

/// A value of an unknown, under a condition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Root {
    pub value: Expr,
    pub condition: Expr,
}

/// The values of an unknown that satisfy an equation.
#[derive(Clone, Debug, Default)]
pub struct Roots {
    pub values: Vec<Root>,
    /// Every solution is among the values.
    pub complete: bool,
}

/// The zeros of `e` by its factors, which finds some where the whole is too
/// much for `solve`.
pub(crate) fn zeros(
    ctx: &Ctx<'_>,
    services: &dyn Services,
    e: Expr,
    unknown: Expr,
) -> Result<Roots, Error> {
    let mut found = Roots {
        values: Vec::new(),
        complete: true,
    };
    let mut ignored = Vec::new();
    let whole = build::unguard(ctx, build::rewritten(ctx, "together", e)?, &mut ignored)?;
    let whole = build::unguard(ctx, build::rewritten(ctx, "factor", whole)?, &mut ignored)?;
    for factor in build::factors(ctx, whole)? {
        let factor = match build::arguments_of(ctx, factor, BuiltinFunction::Power)? {
            Some(&[base, exponent]) => match build::rational_value(ctx, exponent)? {
                // A factor in the denominator is never zero.
                Some(value) if value.signum() < 0 => continue,
                Some(_) => base,
                None => factor,
            },
            _ => factor,
        };
        if !build::mentions(ctx, factor, unknown)? {
            continue;
        }
        let roots = services.solve(ctx, factor, unknown)?;
        found.complete &= roots.complete;
        for root in roots.values {
            if !found.values.contains(&root) {
                found.values.push(root);
            }
        }
    }
    Ok(found)
}

pub trait Services {
    /// An antiderivative of `integrand`, possibly with guards, possibly the
    /// unevaluated integral. Its derivative is `integrand` in either case.
    fn integrate(&self, ctx: &Ctx<'_>, integrand: Expr, variable: Expr) -> Result<Expr, Error>;

    /// The solutions of `e = 0` for the symbol `unknown`.
    fn solve(&self, ctx: &Ctx<'_>, e: Expr, unknown: Expr) -> Result<Roots, Error>;

    /// An equal expression, usually shorter; its guards hold wherever `e`
    /// is defined.
    fn simplify(&self, ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error>;

    /// Whether `e` is zero wherever it is defined. `False` needs a point
    /// where it is not.
    fn is_zero(&self, ctx: &Ctx<'_>, e: Expr) -> Result<Truth, Error>;

    /// Whether `condition` holds wherever it is defined.
    fn always(&self, ctx: &Ctx<'_>, condition: Expr) -> Result<Truth, Error>;
}

/// The areas registered with the workspace, through `ctx`.
#[derive(Clone, Copy, Debug, Default)]
pub struct EngineServices;

impl Services for EngineServices {
    fn integrate(&self, ctx: &Ctx<'_>, integrand: Expr, variable: Expr) -> Result<Expr, Error> {
        match build::operation(
            ctx,
            "integrate",
            &[
                Value::Expr(integrand),
                Value::Expr(variable),
                Value::Text("auto".into()),
            ],
        ) {
            Err(error) if crate::is_recoverable(&error) => {
                build::call(ctx, "integral", &[integrand, variable])
            }
            found => found,
        }
    }

    fn solve(&self, ctx: &Ctx<'_>, e: Expr, unknown: Expr) -> Result<Roots, Error> {
        let others = [Value::List(vec![Value::Expr(unknown)]), Value::Nothing];
        let solution = match build::algebraic(ctx, "solve", e, Some(unknown), &others) {
            Ok(solution) => solution,
            Err(error) if crate::is_recoverable(&error) => return Ok(Roots::default()),
            Err(error) => return Err(error),
        };
        read_solution(ctx, solution)
    }

    fn simplify(&self, ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
        build::rewritten(ctx, "simplify", e)
    }

    fn is_zero(&self, ctx: &Ctx<'_>, e: Expr) -> Result<Truth, Error> {
        let mut guards = Vec::new();
        let value = build::unguard(ctx, self.simplify(ctx, e)?, &mut guards)?;
        if build::is_zero(ctx, value)? {
            return Ok(Truth::True);
        }
        let claim = build::equal(ctx, value, build::integer(ctx, 0)?)?;
        self.always(ctx, claim)
    }

    fn always(&self, ctx: &Ctx<'_>, condition: Expr) -> Result<Truth, Error> {
        match ctx.call_named("always", &[Value::Expr(condition)]) {
            Ok(Value::Truth(truth)) => Ok(truth),
            Ok(Value::Bool(true)) => Ok(Truth::True),
            Ok(Value::Bool(false)) => Ok(Truth::False),
            Ok(_) => Ok(Truth::Unknown),
            Err(error) if crate::is_recoverable(&error) => Ok(Truth::Unknown),
            Err(error) => Err(error),
        }
    }
}

/// Reads the value `solve` returns, `solution(equations, unknowns, cases)`
/// with a set or a piecewise value of sets. Only finite sets give values;
/// any other set makes the answer incomplete.
fn read_solution(ctx: &Ctx<'_>, solution: Expr) -> Result<Roots, Error> {
    use verin_kernel::{BuiltinFunction as F, NodeView};
    let mut guards = Vec::new();
    let solution = build::unguard(ctx, solution, &mut guards)?;
    let NodeView::Call {
        arguments: &[_, _, cases],
        ..
    } = ctx.view(solution)?
    else {
        return Ok(Roots::default());
    };
    if !build::is_call(ctx, solution, "solution")? {
        return Ok(Roots::default());
    }
    let pairs: Vec<(Expr, Expr)> = match build::arguments_of(ctx, cases, F::Piecewise)? {
        Some(arguments) => arguments
            .as_chunks::<2>()
            .0
            .iter()
            .map(|&[set, condition]| (set, condition))
            .collect(),
        None => vec![(cases, build::truth(ctx, true)?)],
    };
    let mut roots = Roots {
        values: Vec::new(),
        complete: true,
    };
    for (set, condition) in pairs {
        let parts = match ctx.view(set)? {
            NodeView::Call { arguments, .. } if build::is_call(ctx, set, "union")? => {
                arguments.to_vec()
            }
            _ => vec![set],
        };
        for part in parts {
            let members = match ctx.view(part)? {
                NodeView::Call { arguments, .. } if build::is_call(ctx, part, "FiniteSet")? => {
                    arguments
                }
                _ => {
                    roots.complete = false;
                    continue;
                }
            };
            for &member in members {
                let mut conditions = guards.clone();
                build::add_condition(ctx, &mut conditions, condition)?;
                let value = build::unguard(ctx, member, &mut conditions)?;
                roots.values.push(Root {
                    value,
                    condition: build::conjunction(ctx, &conditions)?,
                });
            }
        }
    }
    Ok(roots)
}

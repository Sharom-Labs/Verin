//! A finite model the expressions are read in, written without the engine's
//! own walks.
//!
//! Quantifiers range over 0, 1, 2; sums, integrals, limits, and the like
//! add up a few weighted points; a condition is 0 or 1; a value whose guard
//! is false is undefined, and so is everything computed from it.

use verin_kernel::*;

use crate::support::*;

#[derive(Clone)]
pub enum Meaning {
    Number(i128),
    /// A lambda's body and where it was written.
    Function(Expr, Environment),
}

#[derive(Clone, Default)]
pub struct Environment {
    pub symbols: Vec<(Expr, Meaning)>,
    /// Innermost binder first, as slots count.
    pub slots: Vec<Meaning>,
    /// What a call of `f` means: the placeholders that stand for its
    /// arguments, and the expression in them.
    pub definition: Option<(Vec<Expr>, Expr)>,
}

impl Environment {
    fn with(&self, symbols: &[Expr], values: &[i128]) -> Environment {
        let mut inner = self.clone();
        for (&symbol, &value) in symbols.iter().zip(values) {
            inner.symbols.push((symbol, Meaning::Number(value)));
        }
        inner
    }
}

/// The value of `e`, or `None` where it is undefined.
pub fn number(ctx: &Ctx<'_>, e: Expr, at: &Environment) -> Option<i128> {
    match meaning(ctx, e, at)? {
        Meaning::Number(n) => Some(n),
        Meaning::Function(..) => panic!("a function where a number belongs"),
    }
}

fn applied(ctx: &Ctx<'_>, function: Meaning, arguments: Vec<Meaning>) -> Option<i128> {
    let Meaning::Function(body, mut at) = function else {
        panic!("a number was applied")
    };
    at.slots.splice(0..0, arguments);
    number(ctx, body, &at)
}

/// Adds up `value` over `points`, each with its own weight.
fn total<P>(points: &[P], value: impl Fn(&P) -> Option<i128>) -> Option<i128> {
    let weighted = |(i, point)| Some((1 + 2 * i as i128) * value(point)?);
    points.iter().enumerate().map(weighted).sum()
}

pub fn meaning(ctx: &Ctx<'_>, e: Expr, at: &Environment) -> Option<Meaning> {
    if let Some((_, value)) = at.symbols.iter().rev().find(|(symbol, _)| *symbol == e) {
        return Some(value.clone());
    }
    Some(Meaning::Number(match ctx.view(e).unwrap() {
        NodeView::Integer(n) => i128::from(n.to_i64().unwrap()),
        NodeView::Slot(slot) => return Some(at.slots[slot as usize].clone()),
        NodeView::Lambda { body, .. } => return Some(Meaning::Function(body, at.clone())),
        NodeView::Guarded { value, conditions } => {
            for &condition in conditions {
                if number(ctx, condition, at)? == 0 {
                    return None;
                }
            }
            number(ctx, value, at)?
        }
        NodeView::Apply { head, arguments } => {
            let values: Option<Vec<Meaning>> =
                arguments.iter().map(|&a| meaning(ctx, a, at)).collect();
            applied(ctx, meaning(ctx, head, at)?, values?)?
        }
        NodeView::Call {
            function,
            arguments,
        } => called(ctx, function, arguments, at)?,
        view => panic!("no meaning for {view:?}"),
    }))
}

fn called(
    ctx: &Ctx<'_>,
    function: FunctionId,
    arguments: &[Expr],
    at: &Environment,
) -> Option<i128> {
    let value = |e: Expr| number(ctx, e, at);
    let name = &ctx.registry().function_descriptor(function).unwrap().name;
    let truth = |holds: bool| Some(i128::from(holds));
    let one = |bound: Expr, body: Expr| {
        move |&point: &i128| number(ctx, body, &at.with(&[bound], &[point]))
    };
    let points = [0, 1, 2];
    match (name.as_str(), arguments) {
        ("add", _) => arguments.iter().map(|&a| value(a)).sum(),
        ("multiply", _) => arguments.iter().map(|&a| value(a)).product(),
        ("power", &[base, exponent]) => {
            Some(value(base)?.pow(u32::try_from(value(exponent)?).unwrap()))
        }
        ("equal", &[a, b]) => truth(value(a)? == value(b)?),
        ("not_equal", &[a, b]) => truth(value(a)? != value(b)?),
        ("not", &[a]) => Some(1 - value(a)?),
        ("and", _) => arguments
            .iter()
            .map(|&a| value(a))
            .try_fold(1, |a, b| Some(a * b?)),
        ("or", _) => arguments
            .iter()
            .map(|&a| value(a))
            .try_fold(0, |a, b| Some(a.max(b?))),
        ("true", _) => Some(1),
        ("false", _) => Some(0),
        ("for_all", &[x, body]) => {
            let values: Option<Vec<i128>> = points.iter().map(one(x, body)).collect();
            values?.into_iter().min()
        }
        ("exists", &[x, body]) => {
            let values: Option<Vec<i128>> = points.iter().map(one(x, body)).collect();
            values?.into_iter().max()
        }
        ("piecewise", _) => {
            for branch in arguments.chunks(2) {
                if value(branch[1])? == 1 {
                    return value(branch[0]);
                }
            }
            // The branch that held has no defined value and was left out.
            None
        }
        ("integrate" | "h", &[lambda, other]) => {
            let NodeView::Lambda { arity, .. } = ctx.view(lambda).unwrap() else {
                panic!("no lambda to add up")
            };
            let body = meaning(ctx, lambda, at)?;
            let sum = total(&tuples(arity as usize), |point| {
                let point = point.iter().map(|&n| Meaning::Number(n)).collect();
                applied(ctx, body.clone(), point)
            })?;
            let sign = if name == "h" { 1 } else { -1 };
            Some(sign * sum + 5 * value(other)?)
        }
        // The variable is bound in the body, not in the point.
        ("limit", &[body, x, to]) => Some(total(&points, one(x, body))? + 5 * value(to)?),
        // A function of its variable, which the integrand binds.
        ("integral", &[body, x]) => Some(total(&points, one(x, body))? + 7 * value(x)?),
        ("ImageSet", &[element, x]) => total(&points, one(x, element)),
        ("ImageSet", &[element, x, condition]) => total(&points, |point| {
            Some(one(x, condition)(point)? * one(x, element)(point)?)
        }),
        ("solve", &[equations, unknowns]) => {
            let parts = |e| match ctx.view(e).unwrap() {
                NodeView::Call { arguments, .. } => arguments,
                _ => panic!("no tuple"),
            };
            let unknowns = parts(unknowns);
            // A condition on an unknown stays with the equations.
            let (equations, conditions) = match ctx.view(equations).unwrap() {
                NodeView::Guarded { value, conditions } => (value, conditions),
                _ => (equations, &[][..]),
            };
            total(&tuples(unknowns.len()), |point| {
                let at = at.with(unknowns, point);
                for &condition in conditions {
                    if number(ctx, condition, &at)? == 0 {
                        return None;
                    }
                }
                total(parts(equations), |&equation| number(ctx, equation, &at))
            })
        }
        ("f", _) => {
            let (placeholders, body) = at.definition.as_ref().expect("f has a definition");
            let values: Option<Vec<i128>> = arguments.iter().map(|&a| value(a)).collect();
            // The symbols of the definition are the ones outside.
            let mut outside = environment(ctx, &[0, 0, 0]);
            for (symbol, value) in &mut outside.symbols {
                let (_, given) = at.symbols.iter().find(|(s, _)| s == symbol).unwrap();
                *value = given.clone();
            }
            number(ctx, *body, &outside.with(placeholders, &values?))
        }
        _ => panic!("no meaning for {name}"),
    }
}

/// Every tuple over 0, 1, 2.
fn tuples(length: usize) -> Vec<Vec<i128>> {
    (0..length).fold(vec![Vec::new()], |shorter, _| {
        let longer = |tuple: &Vec<i128>| {
            let tuple = tuple.clone();
            (0..3).map(move |last| [&tuple[..], &[last]].concat())
        };
        shorter.iter().flat_map(longer).collect()
    })
}

/// The symbols the expressions use; the last one is an integer, the others
/// are complex.
pub fn symbols(ctx: &Ctx<'_>) -> [Expr; 3] {
    [
        symbol(ctx, "x"),
        symbol(ctx, "y"),
        member(ctx, "n", "Integers"),
    ]
}

/// Values for the free symbols, enough of them to tell the symbols apart.
pub const ASSIGNMENTS: [[i128; 3]; 3] = [[1, 0, 2], [2, 1, 1], [0, 3, 1]];

pub fn environment(ctx: &Ctx<'_>, values: &[i128; 3]) -> Environment {
    Environment::default().with(&symbols(ctx), values)
}

//! Piecewise values: ordered branches `value, condition, ...`, tried in
//! order; a final condition `True` is the otherwise branch. See
//! docs/design/piecewise.md.
//!
//! The canonical form never changes meaning. Construction
//!
//! - drops a branch whose condition the facts prove false, or that repeats
//!   an earlier condition (it can never be chosen);
//! - ends the value at a branch whose condition the facts prove true (it
//!   becomes the otherwise branch);
//! - splices a branch whose value is itself piecewise if it is the last
//!   branch, or if it has an otherwise branch and both sets of tests are total;
//! - merges adjacent branches with the same value when both tests are
//!   total (`c₁ ∨ c₂`); it never skips a test that could be undefined;
//! - floats out the first condition's guards (it is always evaluated) and
//!   the guards every branch value carries (wherever the value is defined,
//!   one of them was chosen);
//! - gives the value itself for a lone otherwise branch, and raises
//!   `Undefined` when no branch is left (no input chooses one).
//!
//! Every other guard stays on its branch (the function keeps its
//! arguments' guards in place). Without an otherwise branch the value is
//! undefined where no condition holds; nothing is attached for it.

mod decide;
mod distribute;

pub use distribute::register as register_piecewise_distribution;
mod facts;
mod logic;

pub use decide::condition_is_total;

use crate::buffer::Buffer;
use verin_kernel::{
    BuiltinFunction, Construction, Ctx, Decorations, Error, ErrorKind, Expr, FunctionDescriptor,
    FunctionProperties, NodeView, RegistrationError, RegistryBuilder, RuleOutcome, Truth,
};

pub use decide::{condition_is_total, decide};

pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.builtin_function(
        BuiltinFunction::Piecewise,
        FunctionDescriptor {
            name: "piecewise".into(),
            decorations: Decorations::default(),
            arity: None,
            properties: FunctionProperties {
                keeps_argument_guards: true,
                ..FunctionProperties::default()
            },
            construct: Some(construct),
            facts: Some(facts::compute),
        },
    )?;
    Ok(())
}

fn construct(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let arguments = construction.arguments();
    if arguments.is_empty() || arguments.len() % 2 != 0 {
        return Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "branches".into(),
            },
            "a piecewise value takes (value, condition) pairs: at least one branch or an otherwise value",
        ));
    }
    let mut branches = Branches::new(Branch {
        value: arguments[0],
        condition: arguments[1],
    });
    let mut changed = false;
    let count = arguments.len() / 2;
    for (index, pair) in arguments.as_chunks::<2>().0.iter().enumerate() {
        changed |= add_branch(construction, &mut branches, pair[0], pair[1])?;
        if is_true(
            ctx,
            branches
                .as_slice()
                .last()
                .map(|branch: &Branch| branch.condition),
        )? {
            // Later branches can never be chosen.
            changed |= index + 1 < count;
            break;
        }
    }
    if branches.is_empty() {
        return Err(Error::new(
            ErrorKind::Undefined { condition: None },
            "the piecewise value is undefined: no branch's condition can hold",
        ));
    }
    changed |= merge_adjacent(construction, &mut branches)?;
    changed |= float_guards(construction, branches.as_mut_slice())?;
    let ctx = construction.ctx();
    if let [only] = branches.as_slice()
        && is_true(ctx, Some(only.condition))?
    {
        construction.cite("Verin.Rules.piecewiseOtherwiseOnly");
        return Ok(RuleOutcome::Replace(only.value));
    }
    if !changed {
        return Ok(RuleOutcome::Keep);
    }
    let mut new = Vec::with_capacity(2 * branches.as_slice().len());
    for branch in branches.as_slice() {
        new.push(branch.value);
        new.push(branch.condition);
    }
    Ok(RuleOutcome::Rebuild(new))
}

#[derive(Clone, Copy)]
struct Branch {
    value: Expr,
    condition: Expr,
}

type Branches = Buffer<Branch, 4>;

fn is_true(ctx: &Ctx<'_>, condition: Option<Expr>) -> Result<bool, Error> {
    Ok(match condition {
        Some(condition) => logic::is_constant(ctx, condition, BuiltinFunction::True)?,
        None => false,
    })
}

/// Adds one given branch (several when its value is a piecewise value to
/// splice), deciding its condition from facts. Returns whether anything
/// differs from the branch as given.
fn add_branch(
    construction: &Construction<'_, '_>,
    branches: &mut Branches,
    value: Expr,
    condition: Expr,
) -> Result<bool, Error> {
    let ctx = construction.ctx();
    if let Some(inner) = splice(construction, value, condition)? {
        for pair in inner.as_chunks::<2>().0.iter() {
            add_decided(construction, branches, pair[0], pair[1])?;
            if is_true(
                ctx,
                branches.as_slice().last().map(|branch| branch.condition),
            )? {
                break;
            }
        }
        return Ok(true);
    }
    add_decided(construction, branches, value, condition)
}

/// `Some(branches)` when a nested partition can be spliced. An otherwise
/// branch needs no conjunction. Earlier branches need an exhaustive inner
/// partition, and joining the tests must not introduce a partial predicate
/// that was previously evaluated only inside the selected branch.
fn splice(
    construction: &Construction<'_, '_>,
    value: Expr,
    condition: Expr,
) -> Result<Option<Vec<Expr>>, Error> {
    let ctx = construction.ctx();
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(value)?
    else {
        return Ok(None);
    };
    if function != BuiltinFunction::Piecewise.id() {
        return Ok(None);
    }
    let last = logic::is_constant(ctx, condition, BuiltinFunction::True)?;
    if !last {
        if !logic::is_constant(ctx, arguments[arguments.len() - 1], BuiltinFunction::True)?
            || !decide::condition_is_total(ctx, condition)?
        {
            return Ok(None);
        }
        for &[_, test] in arguments.as_chunks::<2>().0 {
            if !decide::condition_is_total(ctx, test)? {
                return Ok(None);
            }
        }
    }
    construction.cite(if last {
        "Verin.Rules.piecewiseSpliceLast"
    } else {
        "Verin.Rules.piecewiseSpliceTotal"
    });
    let mut spliced = Vec::with_capacity(arguments.len());
    for pair in arguments.as_chunks::<2>().0.iter() {
        spliced.push(pair[0]);
        spliced.push(logic::conjunction(ctx, condition, pair[1])?);
    }
    Ok(Some(spliced))
}

/// Adds a branch unless its condition is proved false or repeats an
/// earlier one; a condition proved true becomes `True` (the caller stops).
/// Returns whether the branch was dropped or changed.
fn add_decided(
    construction: &Construction<'_, '_>,
    branches: &mut Branches,
    value: Expr,
    condition: Expr,
) -> Result<bool, Error> {
    let ctx = construction.ctx();
    if branches
        .as_slice()
        .iter()
        .any(|branch| branch.condition == condition)
    {
        construction.cite("Verin.Rules.piecewiseDropRepeated");
        return Ok(true);
    }
    let (plain, guards) = match ctx.view(condition)? {
        NodeView::Guarded { value, conditions } => (value, Some(conditions)),
        _ => (condition, None),
    };
    // A fact about a value can hold everywhere that value exists without
    // making its test safe to erase from an ordered evaluation.
    let truth = decide(ctx, plain)?;
    let truth = if matches!(truth, Truth::True | Truth::False)
        && !decide::condition_is_total(ctx, plain)?
    {
        Truth::Unknown
    } else {
        truth
    };
    match truth {
        // A guarded condition proved false still needs its guards where
        // it is reached, so its branch stays.
        Truth::False if guards.is_none() => {
            construction.cite("Verin.Rules.piecewiseDropFalse");
            Ok(true)
        }
        Truth::True => {
            let truth = ctx.construct_builtin(BuiltinFunction::True, &[])?;
            if truth != condition {
                construction.cite(match guards {
                    Some(_) => "Verin.Rules.piecewiseEndGuardedTrue",
                    None => "Verin.Rules.piecewiseEndTrue",
                });
            }
            // Reached, the condition must be defined: its guards go to the
            // value, which is now the otherwise branch.
            let value = match guards {
                Some(guards) => ctx.guarded(value, guards)?,
                None => value,
            };
            branches.push(Branch {
                value,
                condition: truth,
            });
            Ok(truth != condition)
        }
        _ => {
            branches.push(Branch { value, condition });
            Ok(false)
        }
    }
}

/// Merges adjacent branches with the same value and total tests: `c₁ ∨ c₂`.
fn merge_adjacent(
    construction: &Construction<'_, '_>,
    branches: &mut Branches,
) -> Result<bool, Error> {
    let ctx = construction.ctx();
    let mut written = 1;
    let all = branches.as_mut_slice();
    for index in 1..all.len() {
        let branch = all[index];
        let last = &mut all[written - 1];
        if last.value == branch.value
            && decide::condition_is_total(ctx, last.condition)?
            && decide::condition_is_total(ctx, branch.condition)?
        {
            // Removing an absorbing constant or floating a guard out
            // of the disjunction must not skip or require a partial test.
            last.condition = logic::disjunction(ctx, last.condition, branch.condition)?;
            construction.cite("Verin.Rules.piecewiseMergeAdjacent");
            continue;
        }
        if written != index {
            all[written] = branch;
        }
        written += 1;
    }
    let changed = written != all.len();
    for _ in written..all.len() {
        branches.pop();
    }
    Ok(changed)
}

/// Requires the first condition's guards and the guards every value
/// carries, removing them from the branches.
fn float_guards(
    construction: &mut Construction<'_, '_>,
    branches: &mut [Branch],
) -> Result<bool, Error> {
    let ctx = construction.ctx();
    let mut changed = false;
    if let NodeView::Guarded { value, conditions } = ctx.view(branches[0].condition)? {
        for &condition in conditions {
            construction.require(condition);
        }
        construction.cite("Verin.Rules.piecewiseFloatFirstGuard");
        branches[0].condition = value;
        changed = true;
    }
    let NodeView::Guarded {
        conditions: first, ..
    } = ctx.view(branches[0].value)?
    else {
        return Ok(changed);
    };
    let mut common: Vec<Expr> = first.to_vec();
    for branch in &branches[1..] {
        let NodeView::Guarded { conditions, .. } = ctx.view(branch.value)? else {
            return Ok(changed);
        };
        common.retain(|condition| conditions.contains(condition));
    }
    if common.is_empty() {
        return Ok(changed);
    }
    for branch in branches.iter_mut() {
        let NodeView::Guarded { value, conditions } = ctx.view(branch.value)? else {
            continue;
        };
        let rest: Vec<Expr> = conditions
            .iter()
            .copied()
            .filter(|condition| !common.contains(condition))
            .collect();
        branch.value = ctx.guarded(value, &rest)?;
    }
    for condition in common {
        construction.require(condition);
    }
    construction.cite("Verin.Rules.piecewiseFloatCommonGuard");
    Ok(true)
}

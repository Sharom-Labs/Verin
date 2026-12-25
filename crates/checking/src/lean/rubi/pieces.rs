//! Piecewise primitives with parameter-only tests. A single Lean theorem
//! covers every branch, in priority order. Coordinate-dependent tests need
//! a boundary proof and are not treated as constant cases.

use std::fmt::Write;

use verin_kernel::{BuiltinFunction as B, Ctx, Expr, NodeView};

use super::{Domain, Error, Real, Step, T, compose, residual, transport, unsupported};
use crate::lean::statement::{conjunction, push};

fn is_true(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(
        matches!(ctx.view(e)?, NodeView::Call { function, arguments: [] } if function == B::True.id()),
    )
}

pub(super) fn render(
    terms: &mut Real<'_, '_>,
    args: &[Expr],
    x: &str,
    domain: &mut Domain,
) -> Result<String, Error> {
    let [value, condition, rest @ ..] = args else {
        return Err(unsupported("Rubi case split without a default"));
    };
    if is_true(terms.ctx, *condition)? {
        return terms.value(*value, x, domain);
    }
    let test = terms.condition(*condition, "", domain)?;
    let mut yes_guards = Domain::default();
    let yes = terms.value(*value, x, &mut yes_guards)?;
    let mut no_guards = Domain::default();
    let no = render(terms, rest, x, &mut no_guards)?;
    let conditional = |yes: &[String], no: &[String]| {
        format!(
            "(if {test} then {} else {})",
            conjunction(yes),
            conjunction(no)
        )
    };
    if !yes_guards.explicit.is_empty() || !no_guards.explicit.is_empty() {
        push(
            &mut domain.explicit,
            conditional(&yes_guards.explicit, &no_guards.explicit),
        );
    }
    if !yes_guards.real_only.is_empty() || !no_guards.real_only.is_empty() {
        push(
            &mut domain.real_only,
            conditional(&yes_guards.real_only, &no_guards.real_only),
        );
    }
    Ok(format!("(if {test} then {yes} else {no})"))
}

fn first_test(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Expr>, Error> {
    match ctx.view(e)? {
        NodeView::Guarded { value, .. } => first_test(ctx, value),
        NodeView::Call {
            function,
            arguments: [value, condition, ..],
        } if function == B::Piecewise.id() => {
            if is_true(ctx, *condition)? {
                first_test(ctx, *value)
            } else {
                Ok(Some(*condition))
            }
        }
        NodeView::Call { arguments, .. } => {
            for &a in arguments {
                if let Some(test) = first_test(ctx, a)? {
                    return Ok(Some(test));
                }
            }
            Ok(None)
        }
        _ => Ok(None),
    }
}

fn guarded_value(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Guarded { value, .. } => value,
        _ => e,
    })
}

fn specialize(ctx: &Ctx<'_>, e: Expr, test: Expr, yes: bool) -> Result<Expr, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => {
            ctx.guarded(specialize(ctx, value, test, yes)?, conditions)?
        }
        NodeView::Call {
            function,
            arguments,
        } if function == B::Piecewise.id() => {
            let mut args = Vec::new();
            let (pairs, remainder) = arguments.as_chunks::<2>();
            if !remainder.is_empty() {
                return Err(unsupported("invalid Rubi case pairs"));
            }
            for &[value, guard] in pairs {
                if guard == test && !yes {
                    continue;
                }
                let value = specialize(ctx, value, test, yes)?;
                if guard == test || is_true(ctx, guard)? {
                    if args.is_empty() {
                        return Ok(value);
                    }
                    args.extend([value, ctx.construct_builtin(B::True, &[])?]);
                    break;
                }
                args.extend([value, guard]);
            }
            ctx.construct(function, &args)?
        }
        NodeView::Call {
            function,
            arguments,
        } => {
            let children = arguments
                .iter()
                .map(|&a| specialize(ctx, a, test, yes))
                .collect::<Result<Vec<_>, _>>()?;
            if children == arguments {
                e
            } else {
                ctx.construct(function, &children)?
            }
        }
        _ => e,
    })
}

pub(super) fn finish(
    terms: &mut Real<'_, '_>,
    out: &mut String,
    f: Expr,
    value: Expr,
    steps: &[Step<'_>],
    prove_region: bool,
) -> Result<(), Error> {
    plan(
        terms,
        out,
        f,
        value,
        steps,
        "  ",
        Goal::Whole { prove_region },
    )
}

pub(super) fn prove_residual(
    terms: &mut Real<'_, '_>,
    out: &mut String,
    f: Expr,
    value: Expr,
    steps: &[Step<'_>],
    offset: usize,
) -> Result<(), Error> {
    plan(
        terms,
        out,
        f,
        value,
        steps,
        "      ",
        Goal::Residual { offset },
    )
}

#[derive(Clone, Copy)]
enum Goal {
    Whole { prove_region: bool },
    Residual { offset: usize },
}

fn plan(
    terms: &mut Real<'_, '_>,
    out: &mut String,
    f: Expr,
    value: Expr,
    steps: &[Step<'_>],
    indent: &str,
    goal: Goal,
) -> Result<(), Error> {
    let mut plan = Finish {
        terms,
        out,
        f,
        steps,
        remaining: 31,
        goal,
    };
    plan.prove(value, indent, false)
}

struct Finish<'a, 'b, 'c, 'w> {
    terms: &'a mut Real<'c, 'w>,
    out: &'a mut String,
    f: Expr,
    steps: &'b [Step<'b>],
    remaining: usize,
    goal: Goal,
}

impl Finish<'_, '_, '_, '_> {
    fn prove(&mut self, value: Expr, indent: &str, branch: bool) -> Result<(), Error> {
        let ctx = self.terms.ctx;
        if let Some(guard) = first_test(ctx, value)? {
            self.remaining = self
                .remaining
                .checked_sub(1)
                .ok_or_else(|| unsupported("too many Rubi case paths"))?;
            let name = format!("verin_case{}", self.remaining);
            let test = self.terms.condition(guard, "", &mut Domain::default())?;
            writeln!(self.out, "{indent}by_cases {name} : {test}").unwrap();
            for yes in [true, false] {
                let direction = if yes { "left" } else { "right" };
                writeln!(self.out, "{indent}· simp only [ite_eq_{direction} {name}] at verin_region ⊢\n{indent}  have verin_point := Filter.Eventually.self_of_nhds verin_region").unwrap();
                let result = specialize(ctx, value, guard, yes)?;
                self.prove(result, &format!("{indent}  "), true)?;
            }
            return Ok(());
        }
        if let Goal::Whole { prove_region } = self.goal {
            let mut guards = Domain::default();
            self.terms.value(self.f, super::V, &mut guards)?;
            self.terms.value(value, super::V, &mut guards)?;
            if guards.all() != guards.explicit {
                writeln!(self.out, "{indent}have verin_region : {} := by verin_osr_region verin_region\n{indent}have verin_point := Filter.Eventually.self_of_nhds verin_region", super::region(T, &guards.all())).unwrap();
            }
            if prove_region {
                writeln!(
                    self.out,
                    "{indent}refine ⟨by verin_osr_region verin_region, ?_⟩"
                )
                .unwrap();
            }
        }
        let offset = match self.goal {
            Goal::Whole { .. } => 0,
            Goal::Residual { offset } => offset,
        };
        let raw = if branch {
            // The specialized integrand may have different syntax; Lean
            // checks that it agrees with the original under this case test.
            let target = guarded_value(ctx, value)?;
            if let Some((i, _)) = self
                .steps
                .iter()
                .enumerate()
                .find(|(_, s)| guarded_value(ctx, s.result).is_ok_and(|e| e == target))
            {
                format!(
                    "verin_d{} {T} (by verin_osr_region verin_region)",
                    offset + i
                )
            } else {
                residual::differentiate(self.terms, value)?
            }
        } else if matches!(self.goal, Goal::Residual { .. }) {
            residual::differentiate(self.terms, value)?
        } else {
            compose(self.terms, self.f, self.steps)?
        };
        transport(self.out, indent, &raw);
        Ok(())
    }
}

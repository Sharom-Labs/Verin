//! What the conditions of an answer's cases say, and the proof that the cases
//! cover everything and never overlap.

use super::cases::{Case, Goal};
use super::identities::{Sign, real_term};
use crate::checkers::roots::reading::number;
use crate::lean::Terms;
use crate::lean::statement::conjunction;
use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView};
use verin_lean::translation::Domain;

/// That `condition` holds. A test with an operand that may be undefined,
/// such as `1/a ∈ ℝ`, holds where the operand is defined and passes it.
/// Signs are stated over `ℂ`, where `z > 0` also says that `z` is real.
pub(super) fn holds(
    ctx: &Ctx<'_>,
    terms: &mut Terms<'_, '_>,
    condition: Expr,
) -> Result<String, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(condition)?
    else {
        return terms.condition(condition);
    };
    if function == BuiltinFunction::And.id() {
        let parts = arguments
            .iter()
            .map(|&part| holds(ctx, terms, part))
            .collect::<Result<Vec<_>, _>>()?;
        return Ok(conjunction(&parts));
    }
    if function == BuiltinFunction::Element.id()
        && let &[value, domain] = arguments
        && terms.domain(domain)? == Domain::Reals
    {
        let side = terms.side(value)?;
        let mut parts = side.defined;
        parts.push(format!("({}.im = 0)", side.term));
        return Ok(conjunction(&parts));
    }
    if let Some((value, sign)) = sign_test(ctx, condition)? {
        let side = terms.side(value)?;
        let relation = match sign {
            Sign::Positive => '>',
            Sign::Negative => '<',
        };
        let mut parts = side.defined;
        parts.push(format!("({} {relation} (0 : ℂ))", side.term));
        return Ok(conjunction(&parts));
    }
    terms.condition(condition)
}

/// The value that `condition` compares with zero, and the sign it asks for.
fn sign_test(ctx: &Ctx<'_>, condition: Expr) -> Result<Option<(Expr, Sign)>, Error> {
    let NodeView::Call {
        function,
        arguments: &[left, right],
    } = ctx.view(condition)?
    else {
        return Ok(None);
    };
    let sign = if function == BuiltinFunction::Greater.id() {
        Sign::Positive
    } else if function == BuiltinFunction::Less.id() {
        Sign::Negative
    } else {
        return Ok(None);
    };
    Ok(number(ctx, right)?
        .is_some_and(|q| q.is_zero())
        .then_some((left, sign)))
}

pub(super) fn is(ctx: &Ctx<'_>, e: Expr, function: BuiltinFunction) -> Result<bool, Error> {
    Ok(matches!(ctx.view(e)?, NodeView::Call { function: f, .. } if f == function.id()))
}

/// The cases cover everything and never overlap. Of real terms, `facts`
/// says that they are real, or have exactly one of three signs.
pub(super) fn split(
    ctx: &Ctx<'_>,
    terms: &mut Terms<'_, '_>,
    cases: &[Case],
) -> Result<Vec<Goal>, Error> {
    let mut facts: Vec<String> = Vec::new();
    for case in cases {
        let mut pending = vec![case.condition];
        while let Some(condition) = pending.pop() {
            let NodeView::Call {
                function,
                arguments,
            } = ctx.view(condition)?
            else {
                continue;
            };
            let is = |b: BuiltinFunction| function == b.id();
            if is(BuiltinFunction::And) {
                pending.extend_from_slice(arguments);
                continue;
            }
            let sign = sign_test(ctx, condition)?;
            let value = match (sign, arguments) {
                (Some((value, _)), _) => value,
                (None, &[value, _]) if is(BuiltinFunction::Element) => value,
                _ => continue,
            };
            let proof = real_term(&terms.side(value)?.term);
            let fact = if sign.is_some() {
                format!("have := Verin.Replay.signOfReal (Complex.conj_eq_iff_im.mpr {proof})\n")
            } else {
                format!("have := {proof}\n")
            };
            if !facts.contains(&fact) {
                facts.push(fact);
            }
        }
    }
    let facts = facts.concat();
    let search = || format!("{facts}first | tauto | grind\n");
    let texts: Vec<&str> = cases.iter().map(|c| c.text.as_str()).collect();
    let mut tests = Vec::with_capacity(cases.len());
    for case in cases {
        let mut found = Vec::new();
        atoms(ctx, terms, case.condition, String::new(), &mut found)?;
        tests.push(found);
    }
    let mut tree = facts.clone();
    let proof = match decide(ctx, terms, &tests, &mut Vec::new(), &mut tree)? {
        true => tree,
        false => search(),
    };
    let mut goals = vec![(format!("({})", texts.join(" ∨ ")), proof)];
    for (i, a) in texts.iter().enumerate() {
        for (j, b) in texts[..i].iter().enumerate() {
            let proof = match contradiction(ctx, &tests[i], &tests[j])? {
                Some(proof) => format!("intro verin_both\nexact {proof}\n"),
                None => search(),
            };
            goals.push((format!("(¬ ({a} ∧ {b}))"), proof));
        }
    }
    Ok(goals)
}

/// What a branch of the proof that the cases cover everything assumes.
enum Assumed {
    Equality(Expr, Expr, bool),
    Sign(Expr, std::cmp::Ordering),
}

/// Whether `test` holds in this branch; `None` while that is open.
fn decided(ctx: &Ctx<'_>, test: &Test, branch: &[Assumed]) -> Result<Option<bool>, Error> {
    for assumed in branch {
        match (test, assumed) {
            (Test::Equality(l, r, negations), Assumed::Equality(a, b, equal))
                if (l, r) == (a, b) =>
            {
                return Ok(Some(*equal == (negations % 2 == 0)));
            }
            (Test::Equality(l, r, negations), Assumed::Sign(z, sign))
                if l == z && number(ctx, *r)?.is_some_and(|q| q.is_zero()) =>
            {
                return Ok(Some(sign.is_eq() == (negations % 2 == 0)));
            }
            (Test::Sign(z, sign), Assumed::Sign(w, is)) if z == w => {
                return Ok(Some(match sign {
                    Sign::Positive => is.is_gt(),
                    Sign::Negative => is.is_lt(),
                }));
            }
            _ => {}
        }
    }
    Ok(None)
}

/// Proves that one of the cases holds, splitting on one test after another
/// until a case is reached. False when no case is, or after too many splits.
fn decide(
    ctx: &Ctx<'_>,
    terms: &mut Terms<'_, '_>,
    cases: &[Vec<Atom>],
    branch: &mut Vec<Assumed>,
    out: &mut String,
) -> Result<bool, Error> {
    let indent = "  ".repeat(branch.len());
    for (i, case) in cases.iter().enumerate() {
        let mut open = None;
        let mut excluded = false;
        for atom in case {
            match decided(ctx, &atom.test, branch)? {
                Some(true) => {}
                Some(false) => excluded = true,
                None => open = open.or(Some(&atom.test)),
            }
        }
        if excluded {
            continue;
        }
        let Some(test) = open else {
            let mut place = "?_".to_string();
            if i + 1 < cases.len() {
                place = format!("(Or.inl {place})");
            }
            for _ in 0..i {
                place = format!("(Or.inr {place})");
            }
            out.push_str(&format!(
                "{indent}refine {place}\n{indent}repeat' first | assumption | apply And.intro\n{indent}all_goals first | tauto | grind\n"
            ));
            return Ok(true);
        };
        if branch.len() == SPLITS {
            return Ok(false);
        }
        let name = format!("verin_split{}", branch.len());
        // A value whose sign is tested somewhere has three branches.
        let signed = |z: Expr| {
            cases
                .iter()
                .flatten()
                .any(|a| matches!(a.test, Test::Sign(w, _) if w == z))
        };
        let value = match *test {
            Test::Sign(z, _) => Some(z),
            Test::Equality(l, r, _)
                if number(ctx, r)?.is_some_and(|q| q.is_zero()) && signed(l) =>
            {
                Some(l)
            }
            Test::Equality(..) => None,
        };
        let branches = match (value, test) {
            (Some(z), _) => {
                let proof = real_term(&terms.side(z)?.term);
                out.push_str(&format!(
                    "{indent}rcases (Verin.Replay.signOfReal (Complex.conj_eq_iff_im.mpr {proof})).1 with {name} | {name} | {name}\n"
                ));
                use std::cmp::Ordering::{Equal, Greater, Less};
                vec![
                    Assumed::Sign(z, Greater),
                    Assumed::Sign(z, Equal),
                    Assumed::Sign(z, Less),
                ]
            }
            (None, Test::Equality(l, r, _)) => {
                let (left, right) = (terms.side(*l)?.term, terms.side(*r)?.term);
                out.push_str(&format!(
                    "{indent}rcases eq_or_ne {left} {right} with {name} | {name}\n"
                ));
                vec![
                    Assumed::Equality(*l, *r, true),
                    Assumed::Equality(*l, *r, false),
                ]
            }
            (None, Test::Sign(..)) => return Ok(false),
        };
        for assumed in branches {
            out.push_str(&format!("{indent}·\n"));
            branch.push(assumed);
            let done = decide(ctx, terms, cases, branch, out)?;
            branch.pop();
            if !done {
                return Ok(false);
            }
        }
        return Ok(true);
    }
    Ok(false)
}

/// The most splits in one branch of [`decide`].
const SPLITS: usize = 8;

/// A test in a case's condition.
pub(super) struct Atom {
    test: Test,
    /// Where the condition's proof has it, such as `.2.1`.
    pub(super) path: String,
}

enum Test {
    /// `left = right` under this number of negations.
    Equality(Expr, Expr, usize),
    Sign(Expr, Sign),
}

/// The equalities and signs that the proposition of [`holds`] states.
pub(super) fn atoms(
    ctx: &Ctx<'_>,
    terms: &mut Terms<'_, '_>,
    condition: Expr,
    path: String,
    out: &mut Vec<Atom>,
) -> Result<(), Error> {
    if let Some((value, sign)) = sign_test(ctx, condition)? {
        let path = path + &".2".repeat(terms.side(value)?.defined.len());
        out.push(Atom {
            test: Test::Sign(value, sign),
            path,
        });
        return Ok(());
    }
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(condition)?
    else {
        return Ok(());
    };
    if function == BuiltinFunction::And.id() {
        for (i, &part) in arguments.iter().enumerate() {
            let last = if i + 1 < arguments.len() { ".1" } else { "" };
            let path = format!("{path}{}{last}", ".2".repeat(i));
            atoms(ctx, terms, part, path, out)?;
        }
        return Ok(());
    }
    let mut inner = condition;
    let mut negations = 0;
    while let NodeView::Call {
        function,
        arguments,
    } = ctx.view(inner)?
    {
        if function == BuiltinFunction::Not.id() && arguments.len() == 1 {
            negations += 1;
            inner = arguments[0];
            continue;
        }
        let different = function == BuiltinFunction::NotEqual.id();
        if let &[left, right] = arguments
            && (different || function == BuiltinFunction::Equal.id())
        {
            out.push(Atom {
                test: Test::Equality(left, right, negations + usize::from(different)),
                path,
            });
        }
        break;
    }
    Ok(())
}

/// A proof of `False` from tests of both conditions that exclude each other.
fn contradiction(ctx: &Ctx<'_>, a: &[Atom], b: &[Atom]) -> Result<Option<String>, Error> {
    for a in a {
        for b in b {
            let (x, y) = (
                format!("verin_both.1{}", a.path),
                format!("verin_both.2{}", b.path),
            );
            let zero = |left: Expr, right: Expr, value: Expr| -> Result<bool, Error> {
                Ok(left == value && number(ctx, right)?.is_some_and(|q| q.is_zero()))
            };
            let strict = |sign: Sign, positive: &str, zero: &str| match sign {
                Sign::Positive => format!("(ne_of_gt {positive}) {zero}"),
                Sign::Negative => format!("(ne_of_lt {positive}) {zero}"),
            };
            match (&a.test, &b.test) {
                (Test::Equality(l, r, n), Test::Equality(l2, r2, m)) if (l, r) == (l2, r2) => {
                    if *n == m + 1 {
                        return Ok(Some(format!("{x} {y}")));
                    }
                    if *m == n + 1 {
                        return Ok(Some(format!("{y} {x}")));
                    }
                }
                (Test::Sign(z, sign), Test::Equality(l, r, 0)) if zero(*l, *r, *z)? => {
                    return Ok(Some(strict(*sign, &x, &y)));
                }
                (Test::Equality(l, r, 0), Test::Sign(z, sign)) if zero(*l, *r, *z)? => {
                    return Ok(Some(strict(*sign, &y, &x)));
                }
                (Test::Sign(z, s), Test::Sign(w, t)) if z == w && s != t => {
                    return Ok(Some(format!("lt_asymm {x} {y}")));
                }
                _ => {}
            }
        }
    }
    Ok(None)
}

/// The signs a conjunction of conditions states.
pub(super) fn signs(
    ctx: &Ctx<'_>,
    condition: Expr,
    out: &mut Vec<(Expr, Sign)>,
) -> Result<(), Error> {
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(condition)?
    {
        if function == BuiltinFunction::And.id() {
            for &part in arguments {
                signs(ctx, part, out)?;
            }
        } else {
            out.extend(sign_test(ctx, condition)?);
        }
    }
    Ok(())
}

/// The equalities and inequalities a condition states, through `∧` and `¬`.
pub(super) fn relations(
    ctx: &Ctx<'_>,
    condition: Expr,
    negated: bool,
    out: &mut Vec<(Expr, Expr, bool)>,
) -> Result<(), Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(condition)?
    else {
        return Ok(());
    };
    if function == BuiltinFunction::And.id() && !negated {
        for &part in arguments {
            relations(ctx, part, false, out)?;
        }
    } else if function == BuiltinFunction::Not.id()
        && let &[inner] = arguments
    {
        relations(ctx, inner, !negated, out)?;
    } else if let &[left, right] = arguments {
        let equal = function == BuiltinFunction::Equal.id();
        if equal || function == BuiltinFunction::NotEqual.id() {
            out.push((left, right, equal != negated));
        }
    }
    Ok(())
}

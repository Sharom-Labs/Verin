//! The cases from the kernel plan: a fact declared up front and the same
//! fact assumed later give the same result.

use cedar_kernel::*;

use crate::support::*;

/// Whether `a` and `b` have the same structure once `from` in `a` is read
/// as `to` in `b`.
fn same_up_to(ctx: &Ctx<'_>, a: Expr, b: Expr, from: Expr, to: Expr) -> bool {
    if a == from {
        return b == to;
    }
    let all = |left: &[Expr], right: &[Expr]| {
        left.len() == right.len()
            && left
                .iter()
                .zip(right)
                .all(|(&l, &r)| same_up_to(ctx, l, r, from, to))
    };
    match (ctx.view(a).unwrap(), ctx.view(b).unwrap()) {
        (
            NodeView::Call {
                function: f,
                arguments: left,
            },
            NodeView::Call {
                function: g,
                arguments: right,
            },
        ) => f == g && all(left, right),
        (
            NodeView::Guarded {
                value: v,
                conditions: left,
            },
            NodeView::Guarded {
                value: w,
                conditions: right,
            },
        ) => same_up_to(ctx, v, w, from, to) && all(left, right),
        _ => a == b,
    }
}

/// A small expression whose rewrites depend on the sign of `s`.
fn workload(ctx: &Ctx<'_>, s: Expr) -> Result<Expr, Error> {
    let root = root_of_square(ctx, s)?;
    let cube = ctx.power(
        ctx.power(s, int(ctx, 2))?,
        ctx.multiply(int(ctx, 3), half(ctx))?,
    )?;
    ctx.add(ctx.add(root, cube)?, quotient(ctx, s)?)
}

#[test]
fn a_quotient_by_itself_is_one_where_defined() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let (value, guards) = parts(ctx, quotient(ctx, x)?);
        assert_eq!(value, int(ctx, 1));
        assert_eq!(
            guards,
            vec![relation(ctx, BuiltinFunction::NotEqual, x, int(ctx, 0))]
        );
        Ok(())
    });
}

#[test]
fn square_root_of_a_square_declared_positive_up_front() {
    with_ctx(|ctx| {
        let t = member(ctx, "t", "PositiveReals");
        assert_eq!(root_of_square(ctx, t)?, t);
        Ok(())
    });
}

#[test]
fn square_root_of_a_square_assumed_nonnegative_later() {
    with_ctx(|ctx| {
        let t = symbol(ctx, "t");
        let root = root_of_square(ctx, t)?;
        assert_ne!(root, t);
        let condition = relation(ctx, BuiltinFunction::GreaterOrEqual, t, int(ctx, 0));
        let assumed = assume(ctx, root, condition)?;
        assert_eq!(parts(ctx, assumed), (t, vec![condition]));
        Ok(())
    });
}

#[test]
fn declared_and_assumed_facts_give_the_same_result() {
    with_ctx(|ctx| {
        for (domain, function) in [
            ("NonnegativeReals", BuiltinFunction::GreaterOrEqual),
            ("PositiveReals", BuiltinFunction::Greater),
        ] {
            let declared = member(ctx, &format!("u_{domain}"), domain);
            let up_front = workload(ctx, declared)?;
            let t = symbol(ctx, &format!("t_{domain}"));
            let condition = relation(ctx, function, t, int(ctx, 0));
            let later = assume(ctx, workload(ctx, t)?, condition)?;
            let (value, mut guards) = parts(ctx, later);
            let (expected, expected_guards) = parts(ctx, up_front);
            assert!(same_up_to(ctx, value, expected, t, declared), "{domain}");
            // The assumed version also keeps the condition itself.
            guards.retain(|&guard| guard != condition);
            assert_eq!(guards.len(), expected_guards.len(), "{domain}");
            for (guard, expected) in guards.into_iter().zip(expected_guards) {
                assert!(same_up_to(ctx, guard, expected, t, declared), "{domain}");
            }
        }
        Ok(())
    });
}

#[test]
fn membership_and_intervals_are_assumed_like_domains() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let root = root_of_square(ctx, x)?;
        let element = relation(ctx, BuiltinFunction::Element, x, set(ctx, "PositiveReals"));
        assert_eq!(parts(ctx, assume(ctx, root, element)?).0, x);
        let interval = ctx.construct(
            ctx.registry().function("Interval").unwrap(),
            &[
                int(ctx, 1),
                int(ctx, 2),
                ctx.construct_builtin(BuiltinFunction::False, &[])?,
                ctx.construct_builtin(BuiltinFunction::True, &[])?,
            ],
        )?;
        let element = relation(ctx, BuiltinFunction::Element, x, interval);
        assert_eq!(parts(ctx, assume(ctx, root, element)?).0, x);
        // Real is not enough.
        let element = relation(ctx, BuiltinFunction::Element, x, set(ctx, "Reals"));
        assert_eq!(parts(ctx, assume(ctx, root, element)?).0, root);
        Ok(())
    });
}

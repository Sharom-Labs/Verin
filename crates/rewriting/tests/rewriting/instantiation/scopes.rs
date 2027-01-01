//! Calls that bind a symbol by its name: what is inside their scope, what
//! is outside, and what rules may move across it.

use verin_rewriting::substitute_exact;

use super::*;

fn zero(ctx: &Ctx<'_>, e: Expr) -> Expr {
    relation(ctx, BuiltinFunction::Equal, e, int(ctx, 0))
}

fn positive(ctx: &Ctx<'_>, e: Expr) -> Expr {
    relation(ctx, BuiltinFunction::Greater, e, int(ctx, 0))
}

fn quantifier(ctx: &Ctx<'_>, builtin: BuiltinFunction, bound: Expr, body: Expr) -> Expr {
    ctx.construct_builtin(builtin, &[bound, body]).unwrap()
}

/// `e` after one pass of the rule `from → to`.
fn rewritten(ctx: &Ctx<'_>, e: Expr, from: Expr, to: Expr) -> Result<Expr, Error> {
    let rules = rule_set(ctx, &[rule(ctx, from, to)]);
    replace_matching(ctx, e, &rules, ReplaceOptions::default())
}

/// The calls that bind `x` in `body` and take `outside` out of its scope.
fn binding_calls(ctx: &Ctx<'_>, body: Expr, x: Expr) -> Vec<Expr> {
    let unknowns = tuple(ctx, &[x]);
    vec![
        quantifier(ctx, BuiltinFunction::ForAll, x, zero(ctx, body)),
        call(ctx, "limit", &[body, x, int(ctx, 0)]),
        call(ctx, "limit", &[body, x, int(ctx, 0), int(ctx, 1)]),
        call(ctx, "solve", &[tuple(ctx, &[zero(ctx, body)]), unknowns]),
        call(ctx, "ImageSet", &[body, x]),
        call(ctx, "ImageSet", &[int(ctx, 1), x, zero(ctx, body)]),
    ]
}

#[test]
fn a_bound_symbol_is_neither_free_nor_replaced_nor_captured() {
    with_ctx(|ctx| {
        let (x, a) = (symbol(ctx, "x"), symbol(ctx, "a"));
        let with = |a| binding_calls(ctx, call(ctx, "g", &[a, x]), x);
        for (e, expected) in with(a).into_iter().zip(with(int(ctx, 2))) {
            assert_eq!(free_symbols(ctx, e)?, [a]);
            let values = [(x, int(ctx, 3)), (a, int(ctx, 2))];
            assert_eq!(substitute(ctx, e, &values)?, expected);
            // `g(a, x)` with the bound x is not the one outside.
            let part = call(ctx, "g", &[a, x]);
            assert_eq!(substitute_exact(ctx, e, &[(part, a)])?, e);
            assert_eq!(rewritten(ctx, e, x, a)?, e);
            assert_eq!(rewritten(ctx, e, a, int(ctx, 2))?, expected);
            let sum = binder::abstract_body(ctx, e, &[x])?;
            assert_eq!(sum, ctx.lambda(1, e)?);
            let over_a = binder::abstract_body(ctx, e, &[a])?;
            assert_eq!(ctx.apply(over_a, &[int(ctx, 2)])?, expected);
            assert!(refused(&ctx.apply(over_a, &[x]).unwrap_err()));
            assert!(refused(&substitute(ctx, e, &[(a, x)]).unwrap_err()));
            assert!(refused(&rewritten(ctx, e, a, x).unwrap_err()));
        }
        Ok(())
    });
}

#[test]
fn the_point_of_a_limit_is_outside_the_scope_of_its_variable() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let limit = |to| call(ctx, "limit", &[call(ctx, "f", &[x]), x, to]);
        assert_eq!(free_symbols(ctx, limit(x))?, [x]);
        assert_eq!(substitute(ctx, limit(x), &[(x, y)])?, limit(y));
        assert_eq!(substitute(ctx, limit(y), &[(y, x)])?, limit(x));
        assert_eq!(rewritten(ctx, limit(x), x, y)?, limit(y));
        let lambda = binder::abstract_body(ctx, limit(x), &[x])?;
        assert_eq!(ctx.apply(lambda, &[y])?, limit(y));
        Ok(())
    });
}

#[test]
fn the_variable_of_an_integral_follows_a_new_name_only() {
    with_ctx(|ctx| {
        let (x, y, a) = (symbol(ctx, "x"), symbol(ctx, "y"), symbol(ctx, "a"));
        let integral = |a, x| call(ctx, "integral", &[call(ctx, "g", &[a, x]), x]);
        let e = integral(a, x);
        assert_eq!(free_symbols(ctx, e)?, verin_sorted(ctx, &[a, x]));
        assert_eq!(substitute(ctx, e, &[(x, y)])?, integral(a, y));
        assert_eq!(substitute(ctx, e, &[(x, a), (a, x)])?, integral(x, a));
        assert_eq!(substitute(ctx, e, &[(a, y)])?, integral(y, x));
        for values in [[(x, a)], [(a, x)], [(a, add(ctx, &[x, y]))]] {
            assert!(refused(&substitute(ctx, e, &values).unwrap_err()));
        }
        let at_point = substitute(ctx, e, &[(x, int(ctx, 3))]).unwrap_err();
        assert!(at_point.message.contains("no value at a point"));
        // A part about every x may be replaced in the integrand.
        let part = call(ctx, "g", &[a, x]);
        let square = power(ctx, x, int(ctx, 2));
        assert_eq!(
            substitute_exact(ctx, e, &[(part, square)])?,
            call(ctx, "integral", &[square, x])
        );
        let lambda = binder::abstract_body(ctx, e, &[x])?;
        assert_eq!(ctx.apply(lambda, &[y])?, integral(a, y));
        assert!(refused(&ctx.apply(lambda, &[a]).unwrap_err()));
        let at_point = ctx.apply(lambda, &[int(ctx, 3)]).unwrap_err();
        assert!(at_point.message.contains("only a symbol"));
        // Two parameters that meet in the variable.
        let both = binder::abstract_body(ctx, e, &[a, x])?;
        assert!(refused(&ctx.apply(both, &[y, y]).unwrap_err()));
        let slot = ctx.slot(0)?;
        let inner = ctx.apply(both, &[slot, slot]).unwrap_err();
        assert!(refused(&inner));
        assert_eq!(ctx.apply(both, &[y, slot])?, integral(y, slot));
        Ok(())
    });
}

fn verin_sorted(ctx: &Ctx<'_>, symbols: &[Expr]) -> Vec<Expr> {
    sorted(ctx, symbols.to_vec())
}

#[test]
fn a_rule_may_bind_the_symbol_a_placeholder_matched() {
    with_ctx(|ctx| {
        let (x, v, a) = (
            symbol(ctx, "x"),
            placeholder(ctx, "v"),
            placeholder(ctx, "a"),
        );
        let for_all = |x, body| quantifier(ctx, BuiltinFunction::ForAll, x, positive(ctx, body));
        let limit = |body, x| call(ctx, "limit", &[body, x, int(ctx, 0)]);
        let f = |e| call(ctx, "f", &[e]);
        let h = |arguments: &[Expr]| call(ctx, "h", arguments);
        assert_eq!(
            rewritten(ctx, h(&[x]), h(&[v]), for_all(v, f(v)))?,
            for_all(x, f(x))
        );
        let e = h(&[x, f(x)]);
        assert_eq!(
            rewritten(ctx, e, h(&[v, a]), for_all(v, a))?,
            for_all(x, f(x))
        );
        assert_eq!(rewritten(ctx, e, h(&[v, a]), limit(a, v))?, limit(f(x), x));
        Ok(())
    });
}

#[test]
fn a_rule_does_not_let_a_bound_symbol_leave_its_scope() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let (v, a) = (placeholder(ctx, "v"), placeholder(ctx, "a"));
        let for_all = |x, body| quantifier(ctx, BuiltinFunction::ForAll, x, positive(ctx, body));
        let exists = |x, body| quantifier(ctx, BuiltinFunction::Exists, x, body);
        let f = |e| call(ctx, "f", &[e]);
        // True where a does not depend on v, and applied only there.
        let drop = |e| rewritten(ctx, e, for_all(v, a), positive(ctx, a));
        assert_eq!(drop(for_all(x, f(y)))?, positive(ctx, f(y)));
        for kept in [for_all(x, x), for_all(x, f(x))] {
            assert_eq!(drop(kept)?, kept);
            let and = |e| {
                let below = relation(ctx, BuiltinFunction::Less, x, int(ctx, 5));
                ctx.construct_builtin(BuiltinFunction::And, &[e, below])
                    .unwrap()
            };
            assert_eq!(drop(and(kept))?, and(kept));
        }
        // The matched symbol itself is about the scope, too.
        let name = |e| rewritten(ctx, e, for_all(v, a), positive(ctx, v));
        assert_eq!(name(for_all(x, f(y)))?, for_all(x, f(y)));
        // Under a binder of the same symbol it stays what it was.
        let negated = |x, a| {
            let not = ctx.construct_builtin(BuiltinFunction::Not, &[positive(ctx, a)]);
            ctx.construct_builtin(BuiltinFunction::Not, &[exists(x, not.unwrap())])
                .unwrap()
        };
        let e = for_all(x, f(x));
        assert_eq!(
            rewritten(ctx, e, for_all(v, a), negated(v, a))?,
            negated(x, f(x))
        );
        // A condition may talk about it: nothing of it is kept.
        let entry = rule_where(
            ctx,
            for_all(v, a),
            int(ctx, 1),
            relation(ctx, BuiltinFunction::Equal, a, a),
        );
        let e = for_all(x, x);
        let result = replace_matching(ctx, e, &rule_set(ctx, &[entry]), ReplaceOptions::default());
        assert_eq!(result?, int(ctx, 1));
        Ok(())
    });
}

#[test]
fn one_placeholder_is_not_a_bound_and_a_free_symbol_at_once() {
    with_ctx(|ctx| {
        let (x, y, v, a) = (
            symbol(ctx, "x"),
            symbol(ctx, "y"),
            placeholder(ctx, "v"),
            placeholder(ctx, "a"),
        );
        let truth = ctx.construct_builtin(BuiltinFunction::False, &[])?;
        // a = 1 ∧ exists(v, a = 0) is false, as long as a is one number.
        let both = |a, v| {
            let one = relation(ctx, BuiltinFunction::Equal, a, int(ctx, 1));
            let exists = quantifier(ctx, BuiltinFunction::Exists, v, zero(ctx, a));
            tuple(ctx, &[one, exists])
        };
        let f = |e| call(ctx, "f", &[e]);
        assert_eq!(rewritten(ctx, both(f(y), x), both(a, v), truth)?, truth);
        let e = both(f(x), x);
        assert_eq!(rewritten(ctx, e, both(a, v), truth)?, e);
        Ok(())
    });
}

#[test]
fn a_named_operator_is_its_formula() {
    with_ctx(|ctx| {
        let a = symbol(ctx, "a");
        // h ↦ (s ↦ a·h(s))
        let formula = |a| {
            let applied = ctx.apply(ctx.slot(1)?, &[ctx.slot(0)?])?;
            ctx.lambda(1, ctx.lambda(1, multiply(ctx, &[a, applied]))?)
        };
        let shift = ctx.build_operator(Some("Shift"), formula(a)?)?;
        let e = call(ctx, "h", &[shift]);
        let expected = call(
            ctx,
            "h",
            &[ctx.build_operator(None, formula(int(ctx, 2))?)?],
        );
        assert_eq!(substitute(ctx, e, &[(a, int(ctx, 2))])?, expected);
        let lambda = binder::abstract_body(ctx, e, &[a])?;
        assert_eq!(ctx.apply(lambda, &[int(ctx, 2)])?, expected);
        // Nothing in it is replaced: it keeps its name.
        assert_eq!(substitute(ctx, e, &[(symbol(ctx, "x"), a)])?, e);
        Ok(())
    });
}

/// `e = piecewise(A, exists(z, A = z); A + 1, true)` with `A = h(e)`: every
/// level is shared four times, inside and outside a quantifier.
fn shared(ctx: &Ctx<'_>, base: Expr, levels: u32) -> Expr {
    let z = symbol(ctx, "z");
    let truth = ctx.construct_builtin(BuiltinFunction::True, &[]).unwrap();
    (0..levels).fold(base, |e, _| {
        let a = call(ctx, "h", &[e]);
        let equal = relation(ctx, BuiltinFunction::Equal, a, z);
        let exists = quantifier(ctx, BuiltinFunction::Exists, z, equal);
        let other = add(ctx, &[a, int(ctx, 1)]);
        ctx.construct_builtin(BuiltinFunction::Piecewise, &[a, exists, other, truth])
            .unwrap()
    })
}

#[test]
fn shared_scopes_are_walked_once() {
    with_ctx(|ctx| {
        let (x, y, k) = (symbol(ctx, "x"), symbol(ctx, "y"), symbol(ctx, "k"));
        let (e, expected) = (shared(ctx, x, 24), shared(ctx, y, 24));
        assert_eq!(free_symbols(ctx, e)?, [x]);
        assert_eq!(substitute(ctx, e, &[(x, y)])?, expected);
        let lambda = binder::abstract_body(ctx, e, &[x])?;
        assert_eq!(ctx.apply(lambda, &[y])?, expected);
        assert_eq!(rewritten(ctx, e, x, y)?, expected);
        // t ↦ (u ↦ exists(k, t + u = k))
        let sum = add(ctx, &[ctx.slot(1)?, ctx.slot(0)?]);
        let equal = relation(ctx, BuiltinFunction::Equal, sum, k);
        let inner = ctx.lambda(1, quantifier(ctx, BuiltinFunction::Exists, k, equal))?;
        ctx.apply(ctx.lambda(1, inner)?, &[e])?;
        Ok(())
    });
}

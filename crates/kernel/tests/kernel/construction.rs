use std::sync::Arc;

use verin_kernel::*;

use crate::support::*;

#[test]
fn interning_makes_equal_structure_one_handle() {
    with_ctx(|ctx| {
        let x = sym(ctx, "x");
        let one = int(ctx, 1);
        assert_eq!(ctx.add(x, one)?, ctx.add(x, one)?);
        Ok(())
    });
}

#[test]
fn commutative_arguments_are_sorted_canonically() {
    with_ctx(|ctx| {
        let (x, y) = (sym(ctx, "x"), sym(ctx, "y"));
        assert_eq!(ctx.add(x, y)?, ctx.add(y, x)?);
        Ok(())
    });
}

#[test]
fn associative_calls_flatten_and_identities_vanish() {
    with_ctx(|ctx| {
        let (x, y, z) = (sym(ctx, "x"), sym(ctx, "y"), sym(ctx, "z"));
        assert_eq!(ctx.add(ctx.add(x, y)?, z)?, ctx.add(x, ctx.add(y, z)?)?);
        assert_eq!(ctx.add(x, int(ctx, 0))?, x);
        Ok(())
    });
}

#[test]
fn symbols_are_scalar_complex_by_default() {
    with_ctx(|ctx| {
        let facts = ctx.facts(sym(ctx, "x"))?;
        assert!(facts.domain.standard.contains(StandardDomain::COMPLEXES));
        assert!(!facts.domain.standard.contains(StandardDomain::REALS));
        assert!(facts.bits.contains(FactBits::SCALAR));
        Ok(())
    });
}

#[test]
fn slots_are_scalar_complex_like_symbols() {
    with_ctx(|ctx| {
        let (x, slot) = (sym(ctx, "x"), ctx.slot(0)?);
        assert_eq!(*ctx.facts(slot)?, *ctx.facts(x)?);
        // So scalars sort around them, as around symbols.
        assert_eq!(ctx.multiply(slot, x)?, ctx.multiply(x, slot)?);
        Ok(())
    });
}

/// Drops a leading zero argument by asking to rebuild.
fn drop_leading_zero(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let zero = c.ctx().integer(verin_arithmetic::Integer::ZERO)?;
    match c.arguments() {
        [first, rest @ ..] if *first == zero && !rest.is_empty() => {
            c.cite("Test.dropZero");
            Ok(RuleOutcome::Rebuild(rest.to_vec()))
        }
        _ => Ok(RuleOutcome::Keep),
    }
}

/// Keeps the call but requires its first argument to be nonzero.
fn keep_with_guard(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let zero = ctx.integer(verin_arithmetic::Integer::ZERO)?;
    let condition = ctx.construct_builtin(BuiltinFunction::NotEqual, &[c.arguments()[0], zero])?;
    c.require(condition);
    Ok(RuleOutcome::Keep)
}

/// A buggy rule that never settles.
fn always_rebuild(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    Ok(RuleOutcome::Rebuild(c.arguments().to_vec()))
}

fn plain(name: &str, arity: Option<u32>, construct: Option<ConstructRule>) -> FunctionDescriptor {
    FunctionDescriptor {
        arity,
        ..descriptor(name, FunctionProperties::default(), construct)
    }
}

/// The test registry plus: `matrix` (unary, no facts, so not a scalar),
/// `trim` (drops a leading zero by rebuilding), `restless` (always
/// rebuilds), and `Tuple` (holds its arguments).
fn extended() -> Arc<Registry> {
    let mut b = builder();
    b.function(plain("matrix", Some(1), None)).unwrap();
    b.function(plain("trim", None, Some(drop_leading_zero)))
        .unwrap();
    b.function(plain("restless", None, Some(always_rebuild)))
        .unwrap();
    b.function(plain("checked", Some(1), Some(keep_with_guard)))
        .unwrap();
    let holds = FunctionProperties {
        associative: true,
        commutativity: Commutativity::Always,
        identity: Some(Identity::Integer(0)),
        holds_arguments: true,
        keeps_argument_guards: false,
        ..FunctionProperties::default()
    };
    b.builtin_function(BuiltinFunction::Tuple, descriptor("tuple", holds, None))
        .unwrap();
    Arc::new(b.finish(DECLARED).unwrap())
}

fn call(ctx: &Ctx<'_>, name: &str, arguments: &[Expr]) -> Result<Expr, Error> {
    ctx.construct(ctx.registry().function(name).unwrap(), arguments)
}

#[test]
fn non_scalars_keep_their_relative_order() {
    with_registry(extended(), |ctx| {
        let (a, b, x) = (sym(ctx, "a"), sym(ctx, "b"), sym(ctx, "x"));
        let (ma, mb) = (call(ctx, "matrix", &[a])?, call(ctx, "matrix", &[b])?);
        assert_ne!(ctx.multiply(ma, mb)?, ctx.multiply(mb, ma)?);
        // Scalars move to the front in canonical order.
        let product = ctx.multiply(ctx.multiply(mb, x)?, ctx.multiply(a, ma)?)?;
        let NodeView::Call { arguments, .. } = ctx.view(product)? else {
            panic!("expected a call")
        };
        assert_eq!(arguments, &[a, x, mb, ma]);
        Ok(())
    });
}

#[test]
fn removing_every_identity_leaves_the_identity() {
    with_ctx(|ctx| {
        let x = sym(ctx, "x");
        let zero = int(ctx, 0);
        assert_eq!(ctx.add(zero, zero)?, zero);
        assert_eq!(ctx.multiply(int(ctx, 1), x)?, x);
        Ok(())
    });
}

#[test]
fn held_arguments_stay_as_given() {
    with_registry(extended(), |ctx| {
        let (x, y, zero) = (sym(ctx, "x"), sym(ctx, "y"), int(ctx, 0));
        let inner = call(ctx, "tuple", &[y, x])?;
        let outer = call(ctx, "tuple", &[inner, zero])?;
        let NodeView::Call { arguments, .. } = ctx.view(outer)? else {
            panic!("expected a call")
        };
        assert_eq!(arguments, &[inner, zero]);
        assert_ne!(inner, call(ctx, "tuple", &[x, y])?);
        Ok(())
    });
}

#[test]
fn rebuilding_reruns_canonical_form_and_the_rule() {
    with_registry(extended(), |ctx| {
        let (x, zero) = (sym(ctx, "x"), int(ctx, 0));
        assert_eq!(
            call(ctx, "trim", &[zero, zero, x])?,
            call(ctx, "trim", &[x])?
        );
        Ok(())
    });
}

#[test]
fn a_rule_that_never_settles_is_an_internal_error() {
    with_registry(extended(), |ctx| {
        let error = call(ctx, "restless", &[sym(ctx, "x")]).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::Internal));
        Ok(())
    });
}

#[test]
fn wrong_argument_counts_are_rejected() {
    with_registry(extended(), |ctx| {
        let x = sym(ctx, "x");
        let error = call(ctx, "matrix", &[x, x]).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
        Ok(())
    });
}

#[test]
fn applying_a_function_value_or_a_lambda_constructs() {
    with_ctx(|ctx| {
        let (x, y) = (sym(ctx, "x"), sym(ctx, "y"));
        let add = ctx.function_value(BuiltinFunction::Add.id())?;
        assert_eq!(ctx.apply(add, &[y, x])?, ctx.add(x, y)?);
        // (s0 -> s0 + x)(y) is y + x, built through construction.
        let body = ctx.add(ctx.slot(0)?, x)?;
        let lambda = ctx.lambda(1, body)?;
        assert_eq!(ctx.apply(lambda, &[y])?, ctx.add(x, y)?);
        assert_eq!(ctx.apply(lambda, &[int(ctx, 0)])?, x);
        // Any other head makes an application node.
        let applied = ctx.apply(y, &[x])?;
        assert!(matches!(ctx.view(applied)?, NodeView::Apply { head, .. } if head == y));
        Ok(())
    });
}

#[test]
fn a_kept_call_that_required_a_condition_keeps_it_every_time() {
    with_registry(extended(), |ctx| {
        let x = sym(ctx, "x");
        let first = call(ctx, "checked", &[x])?;
        assert!(matches!(ctx.view(first)?, NodeView::Guarded { .. }));
        assert_eq!(call(ctx, "checked", &[x])?, first);
        Ok(())
    });
}

#[test]
fn constructing_from_canonical_arguments_again_gives_the_same_node() {
    with_registry(extended(), |ctx| {
        let (x, y, zero) = (sym(ctx, "x"), sym(ctx, "y"), int(ctx, 0));
        let sum = ctx.add(y, x)?;
        let NodeView::Call { arguments, .. } = ctx.view(sum)? else {
            panic!("expected a call")
        };
        let arguments = arguments.to_vec();
        assert_eq!(ctx.add(arguments[0], arguments[1])?, sum);
        assert_eq!(ctx.add(arguments[1], arguments[0])?, sum);
        // A rebuilt call is reached again from its rebuilt arguments.
        let trimmed = call(ctx, "trim", &[zero, x, y])?;
        assert_eq!(call(ctx, "trim", &[x, y])?, trimmed);
        Ok(())
    });
}

#[test]
fn adding_terms_to_a_long_sum_orders_like_building_it_at_once() {
    with_ctx(|ctx| {
        let names = ["k", "b", "x", "e", "a", "q", "m", "c", "z", "f", "p", "d"];
        let symbols: Vec<Expr> = names.iter().map(|name| sym(ctx, name)).collect();
        let (long, extra) = symbols.split_at(9);
        let sum = ctx.construct_builtin(BuiltinFunction::Add, long)?;
        // Extra terms before, after, and on both sides of the long sum, and
        // a repeated term.
        let mut cases: Vec<Vec<Expr>> = vec![
            vec![sum, extra[0]],
            vec![extra[1], sum],
            vec![extra[2], sum, extra[0], extra[1]],
            vec![sum, long[3], extra[2]],
        ];
        cases.push(vec![extra[0], extra[1], sum, extra[2], long[0]]);
        for case in cases {
            let mut flat = Vec::new();
            for &item in &case {
                if item == sum {
                    flat.extend_from_slice(long);
                } else {
                    flat.push(item);
                }
            }
            flat.reverse();
            let expected = ctx.construct_builtin(BuiltinFunction::Add, &flat)?;
            assert_eq!(
                ctx.construct_builtin(BuiltinFunction::Add, &case)?,
                expected
            );
            let NodeView::Call { arguments, .. } = ctx.view(expected)? else {
                panic!("expected a call")
            };
            assert!(
                arguments
                    .windows(2)
                    .all(|pair| ctx.compare(pair[0], pair[1]) != std::cmp::Ordering::Greater)
            );
        }
        Ok(())
    });
}

/// Collects recorded construction steps.
#[derive(Default)]
struct Constructions(std::sync::Mutex<Vec<ConstructionStep>>);

impl Recorder for Constructions {
    fn record(&self, _step: Step) {}

    fn record_construction(&self, step: &ConstructionRecord<'_>) {
        self.0.lock().unwrap().push(step.to_step());
    }
}

#[test]
fn rules_that_cite_theorems_are_recorded_as_one_step_per_construction() {
    with_registry(extended(), |ctx| {
        let (x, zero) = (sym(ctx, "x"), int(ctx, 0));
        let collector = Arc::new(Constructions::default());
        // Off: citing keeps nothing.
        ctx.with_recorder(collector.clone(), |ctx| call(ctx, "trim", &[zero, x]))?;
        assert!(collector.0.lock().unwrap().is_empty());
        let recording = Arc::new(Settings {
            recording: true,
            ..Settings::default()
        });
        let result = ctx.with_recorder(collector.clone(), |ctx| {
            ctx.with_settings(recording, |ctx| call(ctx, "trim", &[zero, zero, x]))
        })?;
        let steps = collector.0.lock().unwrap();
        assert_eq!(steps.len(), 1);
        let step = &steps[0];
        assert_eq!(step.function, ctx.registry().function("trim").unwrap());
        assert_eq!(step.arguments, vec![zero, zero, x]);
        assert_eq!(step.output, result);
        assert!(step.conditions.is_empty());
        assert!(step.assumed.is_empty());
        let dropped = RuleTheorem("Test.dropZero".into());
        assert_eq!(step.theorems, vec![dropped.clone(), dropped]);
        Ok(())
    });
}

#[test]
#[ignore = "slow: exercises the full expression depth budget"]
fn excessive_nesting_leaves_the_workspace_usable() {
    with_ctx(|ctx| {
        let x = sym(ctx, "x");
        // Shared siblings contribute one level, not the sum of the two paths.
        let mut e = x;
        for _ in 0..16 {
            e = ctx.power(e, e)?;
        }
        for _ in 16..MAX_EXPRESSION_DEPTH {
            e = ctx.lambda(1, e)?;
        }
        let error = ctx.lambda(1, e).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
        assert!(error.message.contains("nesting"));
        assert_eq!(ctx.apply(ctx.lambda(1, ctx.slot(0)?)?, &[x])?, x);
        Ok(())
    });
}

/// `first(a, b)` is `a`.
fn first(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    Ok(RuleOutcome::Replace(c.arguments()[0]))
}

/// A dropped `b**-1` needs `b ≠ 0`; a dropped symbol nothing; anything else
/// is not understood.
fn keep(c: &mut Construction<'_, '_>, outcome: &[Expr]) -> Result<bool, Error> {
    let ctx = c.ctx();
    let zero = ctx.integer(verin_arithmetic::Integer::ZERO)?;
    for argument in c.arguments().to_vec() {
        match ctx.view(argument)? {
            _ if outcome.contains(&argument) => {}
            NodeView::Symbol(_) => {}
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Power.id() => {
                let condition =
                    ctx.construct_builtin(BuiltinFunction::NotEqual, &[arguments[0], zero])?;
                c.require(condition);
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

#[test]
fn a_rule_cannot_drop_an_argument_unnoticed() {
    let mut b = builder();
    b.function(plain("first", Some(2), Some(first))).unwrap();
    b.function(plain("unknown", Some(1), None)).unwrap();
    let audited = FunctionProperties {
        keeps_definedness: true,
        ..FunctionProperties::default()
    };
    b.function(descriptor("audited", audited, Some(first)))
        .unwrap();
    b.keep_definedness(keep).unwrap();
    assert_eq!(
        b.keep_definedness(keep),
        Err(RegistrationError::DuplicateKeepDefinedness)
    );
    with_registry(Arc::new(b.finish(DECLARED).unwrap()), |ctx| {
        let (x, y) = (sym(ctx, "x"), sym(ctx, "y"));
        let reciprocal = ctx.power(y, int(ctx, -1))?;
        let nonzero = ctx.construct_builtin(BuiltinFunction::NotEqual, &[y, int(ctx, 0)])?;
        assert_eq!(call(ctx, "first", &[x, y])?, x);
        assert_eq!(
            call(ctx, "first", &[x, reciprocal])?,
            ctx.guarded(x, &[nonzero])?
        );
        // Not understood: the rule does not apply.
        let kept = call(ctx, "first", &[x, call(ctx, "unknown", &[y])?])?;
        assert_eq!(
            ctx.node_kind(kept)?,
            NodeKind::Call(ctx.registry().function("first").unwrap())
        );
        assert_eq!(call(ctx, "audited", &[x, reciprocal])?, x);
        Ok(())
    });
}

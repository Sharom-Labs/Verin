//! The `substitute_solutions` checker: residuals are checked under their case's condition.
//! Only the proved complete univariate fragment earns proof-level evidence.
use crate::engine::{ErrorKind, EvidenceLevel};
use crate::support::*;

#[test]
fn rational_solutions_are_checked() {
    let _test = verin_test_support::start();
    assert_eq!(evidence(&[], "x^2 - 4", "x"), EvidenceLevel::VerinProved);
    assert_eq!(
        evidence(&[], "x + y = 3 ∧ x - y = 1", "x, y"),
        EvidenceLevel::NumericallyChecked
    );
}

#[test]
fn exact_nonreal_members_are_distinct_complex_roots() {
    let _test = verin_test_support::start();
    assert_eq!(evidence(&[], "x^2 + 1", "x"), EvidenceLevel::VerinProved);
}

#[test]
fn parameter_cases_are_checked() {
    let _test = verin_test_support::start();
    assert_eq!(
        evidence(&[], "a*x - 1", "x"),
        EvidenceLevel::NumericallyChecked
    );
}

#[test]
fn radicals_are_checked() {
    let _test = verin_test_support::start();
    assert_eq!(
        evidence(&[], "x^2 - 2", "x"),
        EvidenceLevel::NumericallyChecked
    );
}

#[test]
#[ignore = "slow: checks all cases of the symbolic quadratic"]
fn the_quadratic_formula_with_an_all_values_case_has_no_evidence() {
    // The branch a = b = c = 0 returns all values, not a finite list
    // that the checker can verify by substitution.
    assert_eq!(
        evidence(&[], "a*x^2 + b*x + c", "x"),
        EvidenceLevel::Unsupported
    );
}

#[test]
#[ignore = "slow: checks the indexed complex boxes as a complete set"]
fn indexed_roots_are_proved_complete() {
    assert_eq!(
        evidence(&[], "x^3 - x - 1", "x"),
        EvidenceLevel::VerinProved
    );
}

#[test]
#[ignore = "slow: families are checked at integer sample points by boxes"]
fn families_are_checked() {
    let level = evidence(&[], "exp(x) - 2", "x");
    assert!(level == EvidenceLevel::NumericallyChecked, "{level:?}");
}

#[test]
fn a_wrong_solution_is_refuted() {
    let _test = verin_test_support::start();
    let verdict = check_answer("x^2 - 4", "x", "x^2 - 9");
    assert!(
        matches!(&verdict, Err(e) if matches!(e.kind, ErrorKind::ClaimRefuted { .. })),
        "{verdict:?}"
    );
}

#[test]
fn a_missing_root_is_refuted() {
    let _test = verin_test_support::start();
    let verdict = check_answer("x^2 - 4", "x", "x - 2");
    assert!(
        matches!(&verdict, Err(e) if matches!(e.kind, ErrorKind::ClaimRefuted { .. })),
        "{verdict:?}"
    );
}

/// A root that substitutes exactly, in a registry with selected checking
/// operations missing or failing. This isolates completeness from solving.
fn check_with_operations(
    run: &verin_execution::Run,
    operations: &[(&str, crate::engine::Implementation)],
) -> Result<EvidenceLevel, crate::engine::Error> {
    use crate::engine::*;
    use std::sync::Arc;

    let mut builder = RegistryBuilder::new();
    verin_core_functions::register(&mut builder).unwrap();
    verin_sets::register(&mut builder).unwrap();
    verin_rewriting::register(&mut builder).unwrap();
    verin_solving::register(&mut builder).unwrap();
    verin_checking::register(&mut builder).unwrap();
    let mut names = [verin_rewriting::OPERATION_NAMES, verin_solving::OPERATIONS].concat();
    for &(name, implementation) in operations {
        builder.operation(name, implementation).unwrap();
        names.push(name);
    }
    let workspace = Workspace::new(Arc::new(builder.finish(&names).unwrap()));
    workspace.run(Arc::new(Settings::default()), run, |ctx| {
        let x = ctx.symbol("x", SymbolOptions::default())?;
        let zero = ctx.integer(Integer::ZERO)?;
        let unknowns = ctx.construct_builtin(BuiltinFunction::Tuple, &[x])?;
        let roots = ctx.construct(ctx.registry().function("FiniteSet").unwrap(), &[zero])?;
        let solution = ctx.construct(
            ctx.registry().function("solution").unwrap(),
            &[x, unknowns, roots],
        )?;
        let checker = ctx.registry().checkers(ctx.operation("solve").unwrap())[0];
        checker(
            ctx,
            &[Value::Expr(x), Value::List(vec![Value::Expr(x)])],
            &Value::Expr(solution),
        )
    })
}

fn one(
    ctx: &crate::engine::Ctx<'_>,
    _: &[crate::engine::Value],
) -> Result<crate::engine::Value, crate::engine::Error> {
    Ok(crate::engine::Value::Expr(
        ctx.integer(crate::engine::Integer::ONE)?,
    ))
}

fn degree(
    ctx: &crate::engine::Ctx<'_>,
    values: &[crate::engine::Value],
) -> Result<crate::engine::Value, crate::engine::Error> {
    use crate::engine::*;
    let Value::Expr(value) = values[0] else {
        unreachable!()
    };
    Ok(Value::Integer(
        if matches!(ctx.view(value)?, NodeView::Symbol(_)) {
            Integer::ONE
        } else {
            Integer::ZERO
        },
    ))
}

#[test]
fn root_count_does_not_require_registered_engine_operations() {
    let _test = verin_test_support::start();
    use crate::engine::Implementation;
    let operations: [(&str, Implementation); 3] =
        [("degree", degree), ("derivative", one), ("gcd", one)];
    assert_eq!(
        check_with_operations(&verin_execution::Run::unlimited(), &operations).unwrap(),
        EvidenceLevel::VerinProved
    );
    for missing in 0..operations.len() {
        let mut reduced = operations.to_vec();
        reduced.remove(missing);
        assert_eq!(
            check_with_operations(&verin_execution::Run::unlimited(), &reduced).unwrap(),
            EvidenceLevel::VerinProved
        );
    }
}

#[test]
fn a_failing_engine_degree_operation_cannot_affect_the_checked_count() {
    let _test = verin_test_support::start();
    use crate::engine::*;
    fn not_polynomial(_: &Ctx<'_>, _: &[Value]) -> Result<Value, Error> {
        Err(Error::new(
            ErrorKind::NotPolynomial,
            "degree check unavailable",
        ))
    }
    assert_eq!(
        check_with_operations(
            &verin_execution::Run::unlimited(),
            &[
                ("degree", not_polynomial),
                ("derivative", one),
                ("gcd", one)
            ]
        )
        .unwrap(),
        EvidenceLevel::VerinProved
    );
}

#[test]
fn resource_errors_inside_root_counting_propagate() {
    let _test = verin_test_support::start();
    use verin_execution::{CancelToken, Clock, EngineMemory, InterruptKind, Limits, Run};
    let token = CancelToken::new();
    token.cancel();
    let memory = EngineMemory::new();
    memory.allocate(2);
    let cancelled = Run::new(
        Limits::default(),
        Clock::system(),
        token,
        EngineMemory::new(),
        1,
    );
    let timed = Run::new(
        Limits {
            time_limit: Some(std::time::Duration::ZERO),
            ..Limits::default()
        },
        Clock::system(),
        CancelToken::new(),
        EngineMemory::new(),
        1,
    );
    let limited = Run::new(
        Limits {
            memory_limit_engine: Some(1),
            ..Limits::default()
        },
        Clock::system(),
        CancelToken::new(),
        memory,
        1,
    );
    for (i, run) in [cancelled, timed, limited].iter().enumerate() {
        let error = check_with_operations(run, &[]).unwrap_err();
        let ErrorKind::LimitReached { interrupt, .. } = error.kind else {
            panic!("{error:?}")
        };
        assert!(matches!(
            (i, interrupt.kind),
            (0, InterruptKind::Cancelled)
                | (1, InterruptKind::TimeLimit { .. })
                | (2, InterruptKind::EngineMemoryLimit { .. })
        ));
    }
}

#[test]
fn repeated_factors_count_once_even_with_a_nonmonic_polynomial() {
    let _test = verin_test_support::start();
    let input = "(2*x-1)^3*(x+3)^2";
    assert_eq!(evidence(&[], input, "x"), EvidenceLevel::VerinProved);
    assert!(
        matches!(check_answer(input,"x","2*x-1"),Err(e) if matches!(e.kind,ErrorKind::ClaimRefuted{..}))
    );
}

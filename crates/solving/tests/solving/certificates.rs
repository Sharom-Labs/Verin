//! The `substitute_solutions` checker: residuals are checked under their case's condition.
//! Engine-dependent checks do not grant proof-level evidence.
use crate::engine::{ErrorKind, EvidenceLevel};
use crate::support::*;

#[test]
fn rational_solutions_are_checked() {
    assert_eq!(
        evidence(&[], "x^2 - 4", "x"),
        EvidenceLevel::NumericallyChecked
    );
    assert_eq!(
        evidence(&[], "x + y = 3 ∧ x - y = 1", "x, y"),
        EvidenceLevel::NumericallyChecked
    );
}

#[test]
fn parameter_cases_are_checked() {
    assert_eq!(
        evidence(&[], "a*x - 1", "x"),
        EvidenceLevel::NumericallyChecked
    );
}

#[test]
fn radicals_are_checked() {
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
#[ignore = "slow: root values are checked by boxes"]
fn root_values_are_checked() {
    let level = evidence(&[], "x^3 - x - 1", "x");
    assert!(level == EvidenceLevel::NumericallyChecked, "{level:?}");
}

#[test]
#[ignore = "slow: families are checked at integer sample points by boxes"]
fn families_are_checked() {
    let level = evidence(&[], "exp(x) - 2", "x");
    assert!(level == EvidenceLevel::NumericallyChecked, "{level:?}");
}

#[test]
fn a_wrong_solution_is_refuted() {
    let verdict = check_answer("x^2 - 4", "x", "x^2 - 9");
    assert!(
        matches!(&verdict, Err(e) if matches!(e.kind, ErrorKind::ClaimRefuted { .. })),
        "{verdict:?}"
    );
}

#[test]
fn a_missing_root_is_refuted() {
    let verdict = check_answer("x^2 - 4", "x", "x - 2");
    assert!(
        matches!(&verdict, Err(e) if matches!(e.kind, ErrorKind::ClaimRefuted { .. })),
        "{verdict:?}"
    );
}

/// A root that substitutes exactly, in a registry with selected checking
/// operations missing or failing. This isolates completeness from solving.
fn check_with_operations(
    operations: &[(&str, crate::engine::Implementation)],
) -> Result<EvidenceLevel, crate::engine::Error> {
    use crate::engine::*;
    use std::sync::Arc;

    let mut builder = RegistryBuilder::new();
    cedar_core_functions::register(&mut builder).unwrap();
    cedar_sets::register(&mut builder).unwrap();
    cedar_rewriting::register(&mut builder).unwrap();
    cedar_solving::register(&mut builder).unwrap();
    cedar_checking::register(&mut builder).unwrap();
    let mut names = [cedar_rewriting::OPERATION_NAMES, cedar_solving::OPERATIONS].concat();
    for &(name, implementation) in operations {
        builder.operation(name, implementation).unwrap();
        names.push(name);
    }
    let workspace = Workspace::new(Arc::new(builder.finish(&names).unwrap()));
    workspace.run(Arc::new(Settings::default()), &Run::unlimited(), |ctx| {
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
fn missing_root_count_operations_leave_evidence_unsupported() {
    use crate::engine::Implementation;
    let operations: [(&str, Implementation); 3] =
        [("degree", degree), ("derivative", one), ("gcd", one)];
    assert_eq!(
        check_with_operations(&operations).unwrap(),
        EvidenceLevel::NumericallyChecked
    );
    for missing in 0..operations.len() {
        let mut reduced = operations.to_vec();
        reduced.remove(missing);
        assert_eq!(
            check_with_operations(&reduced).unwrap(),
            EvidenceLevel::Unsupported
        );
    }
}

#[test]
fn a_failed_degree_check_is_not_evidence_of_completeness() {
    use crate::engine::*;
    fn not_polynomial(_: &Ctx<'_>, _: &[Value]) -> Result<Value, Error> {
        Err(Error::new(
            ErrorKind::NotPolynomial,
            "degree check unavailable",
        ))
    }
    assert_eq!(
        check_with_operations(&[
            ("degree", not_polynomial),
            ("derivative", one),
            ("gcd", one)
        ])
        .unwrap(),
        EvidenceLevel::Unsupported
    );
}

#[test]
fn resource_errors_inside_root_counting_propagate() {
    use crate::engine::*;
    use cedar_execution::{Interrupt, InterruptKind};
    use std::time::Duration;

    const TIME: InterruptKind = InterruptKind::TimeLimit {
        limit: Duration::from_millis(1),
        elapsed: Duration::from_millis(2),
    };
    const MEMORY: InterruptKind = InterruptKind::MemoryLimit {
        limit: 100,
        measured: 200,
    };
    fn time_limit(_: &Ctx<'_>, _: &[Value]) -> Result<Value, Error> {
        Err(Interrupt { kind: TIME }.into())
    }
    fn memory_limit(_: &Ctx<'_>, _: &[Value]) -> Result<Value, Error> {
        Err(Interrupt { kind: MEMORY }.into())
    }
    fn cancelled(_: &Ctx<'_>, _: &[Value]) -> Result<Value, Error> {
        let token = cedar_execution::CancelToken::new();
        token.cancel();
        let run = Run::new(
            cedar_execution::Limits::default(),
            cedar_execution::Clock::system(),
            token,
            cedar_execution::EngineMemory::new(),
            1,
        );
        Err(run.check().unwrap_err().into())
    }
    let checks: [(&str, Implementation, InterruptKind); 3] = [
        ("degree", time_limit, TIME),
        ("derivative", cancelled, InterruptKind::Cancelled),
        ("gcd", memory_limit, MEMORY),
    ];
    for (name, failing, expected) in checks {
        let mut operations: [(&str, Implementation); 3] =
            [("degree", degree), ("derivative", one), ("gcd", one)];
        operations.iter_mut().find(|op| op.0 == name).unwrap().1 = failing;
        let error = check_with_operations(&operations).unwrap_err();
        assert!(
            matches!(&error.kind, ErrorKind::LimitReached { interrupt, .. }
                         if interrupt.kind == expected),
            "{name}: {error:?}"
        );
    }
}

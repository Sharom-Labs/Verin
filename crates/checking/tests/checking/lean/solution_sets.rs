//! Solution sets with letters, radicals, and complex roots: Lean proves
//! that every listed value is a solution and that there are no others.
//! Regular tier: which answers get a theorem for the whole claim. Slow
//! tier: Lean accepts those, and nothing false is certified.

use super::*;
use verin_api::SolvingOperations;

fn parse(ctx: &Ctx<'_>, text: &str) -> Result<Expr, Error> {
    verin_parsing::parse(ctx, text, false)
}

/// The certificate of `solve(equation, x)`.
fn solved(ctx: &Ctx<'_>, equation: &str) -> Result<Certificate, Error> {
    let (equation, x) = (parse(ctx, equation)?, symbol(ctx, "x"));
    let (answer, recording) = record(ctx, |ctx| ctx.solve(equation, &[x], Default::default()));
    recording.certificate(ctx, answer?)
}

/// The certificate that claims `cases` as the solution set of `equation`.
fn claimed(ctx: &Ctx<'_>, equation: &str, cases: &str) -> Result<Certificate, Error> {
    let (equation, x) = (parse(ctx, equation)?, symbol(ctx, "x"));
    let header = ctx.claim_call(BuiltinFunction::Tuple, &[equation])?;
    let unknowns = ctx.claim_call(BuiltinFunction::Tuple, &[x])?;
    let solution = ctx.registry().function("solution").unwrap();
    let result = ctx.construct(solution, &[header, unknowns, parse(ctx, cases)?])?;
    let payload = vec![equation, unknowns, result];
    Ok(Certificate {
        kind: ctx.registry().certificate_kind("solution_set").unwrap(),
        claim: ctx.claim_call(BuiltinFunction::Tuple, &payload)?,
        payload,
        cites: Vec::new(),
    })
}

const COMPLETE: &[&str] = &[
    // Rational, real irrational, and complex roots.
    "x^2 - 5*x + 6",
    "x^2 - 2*x + 1",
    "x^2 - 2",
    "x^2 - x - 1",
    "x^2 - 8",
    "x^2 + 1",
    "x^2 + x + 1",
    "2*x^2 + 3*x + 5",
    // Letters, with every case.
    "a*x - 1",
    "a*x + b",
    "x^2 + b*x + c",
    "x^2 - a",
    "a*x^2 - 1",
    "a*x^2 + x",
    "a*x^2 + b*x + c",
    "(a - 1)*x - 1",
    // Products, squares, biquadratic equations, and denominators.
    "x^4 - 5*x^2 + 6",
    "x^4 + x^2 + 1",
    "(x - 1)^2*(x^2 - 2)",
    "(x^2 - 2)*(x^2 + 1)",
    "x + 1/x - 3",
    "1/x - 2",
    "a/x - 1",
    "x/a - 1",
    // Coefficients that are radicals.
    "x^2 - 2^(1/2)*x - 1",
    "x^2 + (-1)^(1/2)*x + 1",
    // No solution, and every number.
    "x - x + 1",
    "x - x",
];

/// Asks Lean about the answers to all of `equations` at once.
fn all_certified(equations: &[&str], solve: impl Fn(&Ctx<'_>, &str) -> Result<Certificate, Error>) {
    let project = lean_project();
    with_ctx(|ctx| {
        let certificates = equations
            .iter()
            .map(|e| solve(ctx, e))
            .collect::<Result<Vec<_>, _>>()?;
        let start = std::time::Instant::now();
        let result = lean_certify(ctx, &certificates, &project, None)?;
        eprintln!("{} answers in {:?}", equations.len(), start.elapsed());
        let mut failed = Vec::new();
        for (i, (e, level)) in equations.iter().zip(&result.levels).enumerate() {
            if *level != EvidenceLevel::LeanCertified {
                let claim = lean_claim(ctx, &certificates[i])?;
                let verdict = verin_lean::check(&project, &[claim], None)
                    .unwrap()
                    .verdicts;
                let reason = &result.reasons[i];
                failed.push(format!("{e}: {level:?}, {reason:?}, {verdict:?}"));
            }
        }
        assert!(failed.is_empty(), "{}", failed.join("\n"));
        Ok(())
    });
}

#[test]
#[ignore = "slow: runs Lean"]
fn lean_certifies_complete_solution_sets() {
    all_certified(COMPLETE, solved);
}

#[test]
#[ignore = "slow: runs Lean"]
fn lean_certifies_complete_sets_of_real_solutions() {
    all_certified(REAL, real_solved);
}

/// Real unknowns: only real roots are listed, and the signs of the
/// discriminant are cases.
const REAL: &[&str] = &[
    "r^2 - 2",
    "r^2 - r - 1",
    "r^2 + 1",
    "r^2 + r + 1",
    "r^2 - 2*r + 1",
    "r^3 - 1",
    "r^4 - 1",
    "r^4 - 5*r^2 + 6",
    "r^2 - p",
    "p*r - 1",
    "p*r + q",
    "p*r^2 + q*r + s",
];

fn real_solved(ctx: &Ctx<'_>, equation: &str) -> Result<Certificate, Error> {
    for name in ["r", "p", "q", "s"] {
        member(ctx, name, "Reals");
    }
    let (equation, r) = (parse(ctx, equation)?, member(ctx, "r", "Reals"));
    let (answer, recording) = record(ctx, |ctx| ctx.solve(equation, &[r], Default::default()));
    recording.certificate(ctx, answer?)
}

/// False answers: a wrong root, a missing root, a dropped condition, a
/// missing case, cases that overlap, and a false claim about all numbers.
const FALSE: &[(&str, &str)] = &[
    ("x^2 - 2", "FiniteSet(2^(1/2))"),
    ("x^2 - 2", "FiniteSet(-2^(1/2), 2^(1/2), 2)"),
    ("x^2 - 2", "FiniteSet()"),
    ("x^2 + 1", "FiniteSet((-1)^(1/2))"),
    ("x^2 + x + 1", "FiniteSet(1/2, -1/2)"),
    ("a*x - 1", "FiniteSet(1/a)"),
    ("a*x - 1", "Piecewise((FiniteSet(1/a), a ≠ 0))"),
    (
        "a*x - 1",
        "Piecewise((FiniteSet(1/a), a ≠ 0), (FiniteSet(0), a = 0))",
    ),
    (
        "a*x - 1",
        "Piecewise((FiniteSet(1/a), a ≠ 0), (FiniteSet(), b = 0))",
    ),
    (
        "a*x",
        "Piecewise((FiniteSet(0), a ≠ 0), (FiniteSet(), a = 0))",
    ),
    ("a*x", "FiniteSet(0)"),
    ("a*x - 1", "ImageSet(x, x)"),
    (
        "a*x^2 + b*x + c",
        "FiniteSet((-b - (b^2 - 4*a*c)^(1/2))/(2*a), (-b + (b^2 - 4*a*c)^(1/2))/(2*a))",
    ),
    ("x^2 + b*x + c", "FiniteSet((-b + (b^2 - 4*c)^(1/2))/2)"),
    (
        "x^2 + b*x + c",
        "FiniteSet((-b - (b^2 + 4*c)^(1/2))/2, (-b + (b^2 + 4*c)^(1/2))/2)",
    ),
];

/// No false answer is certified, also when Lean is asked. Verin refutes
/// most of them itself.
#[test]
#[ignore = "slow: runs Lean"]
fn lean_certifies_no_false_solution_set() {
    let project = lean_project();
    with_ctx(|ctx| {
        let mut asked = Vec::new();
        for (equation, answer) in FALSE {
            let certificate = claimed(ctx, equation, answer)?;
            match verin_checking::check_certificate(ctx, &certificate) {
                Err(error) => assert!(
                    matches!(error.kind, ErrorKind::ClaimRefuted { .. }),
                    "{equation}, {answer}: {error:?}"
                ),
                Ok(level) => {
                    assert_ne!(level, EvidenceLevel::VerinProved, "{equation}, {answer}");
                    asked.push(certificate);
                }
            }
        }
        assert!(asked.len() > 4);
        let result = lean_certify(ctx, &asked, &project, None)?;
        for ((certificate, level), reason) in asked.iter().zip(&result.levels).zip(&result.reasons)
        {
            assert_ne!(*level, EvidenceLevel::LeanCertified, "{certificate:?}");
            assert!(reason.is_some());
        }
        Ok(())
    });
}

/// Honest proofs of changed statements: Lean rejects each.
#[test]
#[ignore = "slow: runs Lean"]
fn lean_rejects_changed_statements_about_the_general_quadratic() {
    let project = lean_project();
    with_ctx(|ctx| {
        let claim = lean_claim(ctx, &solved(ctx, "a*x^2 + b*x + c")?)?;
        let changed = |from: &str, to: &str| {
            assert!(claim.statement.contains(from), "{}", claim.statement);
            let mut changed = claim.clone();
            changed.statement = claim.statement.replace(from, to);
            changed
        };
        let claims = [
            claim.clone(),
            // The condition a ≠ 0 dropped everywhere, c ≠ 0 dropped, and the
            // discriminant with the wrong sign.
            changed("(a ≠ (0 : ℂ))", "True"),
            changed("(c ≠ (0 : ℂ))", "True"),
            changed("(-4 : ℂ)", "(4 : ℂ)"),
        ];
        let verdicts = verin_lean::check(&project, &claims, None).unwrap().verdicts;
        assert_eq!(verdicts[0], Verdict::Accepted);
        for (i, verdict) in verdicts.iter().enumerate().skip(1) {
            assert!(matches!(verdict, Verdict::Rejected(_)), "{i}");
        }
        Ok(())
    });
}

/// What Verin found of a partly solved equation: Lean proves that each
/// value is a solution, and the level says nothing more.
#[test]
#[ignore = "slow: runs Lean"]
fn lean_proves_the_listed_part_of_an_unsolved_equation() {
    let project = lean_project();
    with_ctx(|ctx| {
        let certificates = PARTLY
            .iter()
            .map(|e| solved(ctx, e))
            .collect::<Result<Vec<_>, _>>()?;
        let result = lean_certify(ctx, &certificates, &project, None)?;
        for (i, e) in PARTLY.iter().enumerate() {
            let reason = result.reasons[i].as_deref().unwrap_or_default();
            assert!(result.partly[i], "{e}: {reason}");
            assert_eq!(result.levels[i], EvidenceLevel::Unsupported, "{e}");
            assert!(reason.contains("every listed value is a solution"));
        }
        Ok(())
    });
}

const PARTLY: &[&str] = &[
    "(x - 1)*(cos(x) - x)",
    "x^2*(exp(x) + x)",
    "(x^2 - 2)*(exp(x) + x)",
];

/// The text of the theorem, without Lean.
#[test]
fn the_theorem_covers_every_case_of_an_equation_with_a_letter() {
    with_ctx(|ctx| {
        let claim = lean_claim(ctx, &solved(ctx, "a*x - 1")?)?;
        let squeezed = claim
            .statement
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ");
        for part in [
            // No other solution, and none where a = 0.
            "((a ≠ (0 : ℂ)) → ∀ verin_x : ℂ,",
            "verin_x → verin_x = (a ^ (-1 : ℂ))) ∧",
            "((a = (0 : ℂ)) → ∀ verin_x : ℂ,",
            "verin_x → False) ∧",
            // The value is defined and solves the equation.
            "((a ≠ (0 : ℂ)) → ((a ≠ 0) ∧ ((fun (verin_unknown_0 : ℂ) =>",
            // The cases cover every a, without overlap.
            "((a ≠ (0 : ℂ)) ∨ (a = (0 : ℂ)))",
            "(¬ ((a = (0 : ℂ)) ∧ (a ≠ (0 : ℂ))))",
        ] {
            assert!(squeezed.contains(part), "{part}\n{squeezed}");
        }
        Ok(())
    });
}

/// A theorem that leaves out a solution is never offered as the whole
/// claim, whatever Lean would say of it.
#[test]
fn an_answer_with_a_missing_root_has_no_proof_of_completeness() {
    with_ctx(|ctx| {
        let one = "Piecewise((FiniteSet(a^(1/2)), a ≠ 0), (FiniteSet(0), a = 0))";
        let missing = claimed(ctx, "x^2 - a", one)?;
        let raised = raised_by_acceptance(ctx, &[missing])?;
        assert_ne!(raised.levels[0], EvidenceLevel::LeanCertified);
        assert!(raised.partly[0]);
        Ok(())
    });
}

#[test]
fn an_answer_with_an_unsolved_part_is_not_raised() {
    with_ctx(|ctx| {
        let partly = solved(ctx, PARTLY[0])?;
        let raised = raised_by_acceptance(ctx, &[partly])?;
        assert_eq!(raised.levels, [EvidenceLevel::Unsupported]);
        let reason = raised.reasons[0].as_ref().unwrap();
        assert!(reason.contains("not that the list is complete"), "{reason}");
        Ok(())
    });
}

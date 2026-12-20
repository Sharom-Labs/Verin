//! Antiderivatives follow the variable's domain.
use crate::support::*;

#[test]
fn a_real_variable_takes_the_magnitude() {
    assert_eq!(real_integral("1/x"), "log(|x|)  (x ≠ 0)");
    assert_eq!(
        real_integral("1/(x**2 - 1)"),
        "-log(|x + 1|)/2 + log(|x - 1|)/2  (x² - 1 ≠ 0)"
    );
    assert_eq!(
        real_integral("1/(x**2 - 2)"),
        "-log(|x + √2|)·√2/4 + log(|x - √2|)·√2/4  (x² - 2 ≠ 0)"
    );
}

#[test]
fn a_positive_variable_needs_no_magnitude() {
    assert_eq!(
        integral_declared(&[("x", "PositiveReals")], "1/x", "x"),
        "log(x)"
    );
}

#[test]
fn conjugate_residues_become_arctangents() {
    assert_eq!(real_integral("1/(x**2 + 1)"), "arctan(x)");
}

#[test]
fn an_irrational_pair_becomes_an_arctangent() {
    assert_eq!(real_integral("1/(x**2 + 2)"), "arctan(x·√2/2)·√2/2");
}

#[test]
fn real_and_conjugate_residues_together() {
    assert_eq!(
        real_integral("1/(x**3 + 1)"),
        "-log(x² - x + 1)/6 + arctan(2·(x - 1/2)·√3/3)·√3/3 + log(|x + 1|)/3  (x³ + 1 ≠ 0)"
    );
}

#[test]
#[ignore = "slow: three arctangents from a degree-six denominator"]
fn rioboo_avoids_spurious_jumps() {
    // Bronstein's example: arctangents of polynomials, continuous on the
    // whole real line, not `2 arctan` of a quotient with real poles. The
    // input guard is redundant: the denominator is (x³ − 3x)² + (x² − 2)²,
    // whose two squares cannot vanish at the same real point.
    assert_eq!(
        real_integral("(x**4 - 3*x**2 + 6)/(x**6 - 5*x**4 + 5*x**2 + 4)"),
        "(2·arctan(x) + 2·arctan(x⁵/2 - 3·x³/2 + x/2) + 2·arctan(x³))/2  (x⁶ - 5·x⁴ + 5·x² + 4 ≠ 0)"
    );
}

#[test]
#[ignore = "slow: algebraic residue pairs"]
fn higher_real_residues() {
    use crate::engine::*;
    use verin_checking::{RecordedStep, check_certificate, record};
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        for (input, exact) in [
            ("1/(x^4+1)", true),
            ("1/(x^3+x+1)", false),
            ("1/(x^4+x+1)", false),
            ("2*x/(x^8+1)", true),
            // Substitute x+1/x in the quartic: a naive arctangent of A/B
            // breaks at x=0 even though the rational integrand is regular.
            ("(x^2-1)*x^2/((x^2+1)^4+x^4)", true),
        ] {
            let f = parse(ctx, input);
            let (res, rec) = record(ctx, |ctx| integrate_with(ctx, f, "x", "auto"));
            let value = res?;
            assert!(text(ctx, value).contains("arctan"), "{input}");
            let mut pending = vec![value];
            while let Some(e) = pending.pop() {
                match ctx.view(e)? {
                    NodeView::Guarded { value, .. } => pending.push(value),
                    NodeView::Call { function, .. }
                        if Some(function) == ctx.registry().function("root") =>
                    {
                        assert!(
                            ctx.facts(e)?
                                .domain
                                .standard
                                .contains(StandardDomain::REALS)
                        );
                    }
                    NodeView::Call { arguments, .. } => pending.extend_from_slice(arguments),
                    _ => {}
                }
            }
            let at_zero =
                ctx.substitute(value, &[(x, parse(ctx, "0"))], SubstituteOptions::default())?;
            assert!(ctx.is_complete(at_zero, IsCompleteOptions::default())?);
            let cert = rec
                .steps()
                .into_iter()
                .find_map(|step| match step {
                    RecordedStep::Operation(op)
                        if Some(op.operation) == ctx.operation("integrate") =>
                    {
                        op.certificate
                    }
                    _ => None,
                })
                .unwrap();
            let level = check_certificate(ctx, &cert)?;
            if exact {
                assert_eq!(level, EvidenceLevel::NumericallyChecked, "{input}");
            } else {
                assert!(
                    matches!(level, EvidenceLevel::NumericallyChecked),
                    "{input}: {level:?}"
                );
            }
        }
        Ok(())
    });
}

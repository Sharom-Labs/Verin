use super::*;
fn gcd(ctx: &Ctx<'_>) -> Result<Certificate, Error> {
    let x = symbol(ctx, "x");
    let a = ctx.add(ctx.power(x, int(ctx, 2))?, int(ctx, -1))?;
    let b = ctx.add(ctx.power(x, int(ctx, 2))?, ctx.multiply(int(ctx, -1), x)?)?;
    let (g, r) = record(ctx, |ctx| ctx.gcd(a, b, Default::default()));
    r.certificate(ctx, g?)
}
#[test]
fn gcd_is_polynomial_divisibility_and_bezout() {
    with_ctx(|ctx| {
        let mut c = gcd(ctx)?;
        let l = lean_claim(ctx, &c)?;
        assert!(
            l.statement.contains("MvPolynomial (Fin 1) ℚ")
                && l.statement.matches('∣').count() == 2
                && l.statement.contains(" = ")
        );
        c.payload[2] = int(ctx, 1);
        assert!(lean_claim(ctx, &c).is_err());
        Ok(())
    });
}
fn accepts(ctx: &Ctx<'_>, c: &Certificate) -> Result<(), Error> {
    let instant = std::time::Instant::now();
    let result = lean_certify(ctx, std::slice::from_ref(c), &lean_project(), None)?;
    eprintln!("replay {:?}: {:?}", c.kind, instant.elapsed());
    assert_eq!(
        result.levels,
        [EvidenceLevel::LeanCertified],
        "{:?}",
        result.reasons
    );
    Ok(())
}
#[test]
#[ignore = "slow: runs Lean"]
fn gcd_replay() {
    with_ctx(|ctx| {
        let mut c = gcd(ctx)?;
        accepts(ctx, &c)?;
        c.payload[3] = int(ctx, 0);
        let claim = lean_claim(ctx, &c)?;
        assert!(matches!(
            cedar_lean::check(&lean_project(), &[claim], None)
                .unwrap()
                .verdicts[0],
            Verdict::Rejected(_)
        ));
        Ok(())
    });
}

//! Adapted from SymPy 1.14.0 test_minpoly_issue_23677 (BSD-3-Clause).
use super::symbol;
use crate::session::Session;
use verin::*;

pub fn cubic_pair(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let parse = |s: &str| ctx.parse(s, ParseOptions::default());
    let x = symbol(ctx, "x")?;
    let p = parse("4000000*x**3 - 239960000*x**2 + 4782399900*x - 31663998001")?;
    let r1 = ctx.root_of(p, x, &Integer::ZERO, RootOfOptions::default())?;
    let r2 = ctx.root_of(p, x, &Integer::ONE, RootOfOptions::default())?;
    let expr = parse(
        "7680000000000000000*r1**4*r2**4 - 614323200000000000000*r1**4*r2**3
            + 18458112576000000000000*r1**4*r2**2 - 246896663036160000000000*r1**4*r2
            + 1240473830323209600000000*r1**4 - 614323200000000000000*r1**3*r2**4
            - 1476464424954240000000000*r1**3*r2**2 - 99225501687553535904000000*r1**3
            + 18458112576000000000000*r1**2*r2**4 - 1476464424954240000000000*r1**2*r2**3
            - 593391458458356671712000000*r1**2*r2 + 2981354896834339226880720000*r1**2
            - 246896663036160000000000*r1*r2**4 - 593391458458356671712000000*r1*r2**2
            - 39878756418031796275267195200*r1 + 1240473830323209600000000*r2**4
            - 99225501687553535904000000*r2**3 + 2981354896834339226880720000*r2**2 -
            39878756418031796275267195200*r2 + 200361370275616536577343808012",
    )?;
    let expr = ctx.substitute(
        expr,
        &[(symbol(ctx, "r1")?, r1), (symbol(ctx, "r2")?, r2)],
        SubstituteOptions::default(),
    )?;
    let result =
        session.measure(|| ctx.minimal_polynomial(expr, x, MinimalPolynomialOptions::default()))?;
    let expected = "x**3 + 59426520028417434406408556687919*x**2 + 1161475464966574421163316896737773190861975156439163671112508400*x + 7467465541178623874454517208254940823818304424383315270991298807299003671748074773558707779600";
    if result != parse(expected)? {
        return Err(Error::new(
            ErrorKind::Internal,
            format!("wrong minimal polynomial: {}", super::text(ctx, result)?),
        ));
    }
    super::text(ctx, result)
}

/// The workload ids of this module.
pub(crate) fn programs() -> Vec<(String, crate::session::Program)> {
    vec![(
        "sympy-test:polys/numberfields/tests/test_minpoly.py::test_minpoly_issue_23677".into(),
        cubic_pair,
    )]
}

//! Adapted from SymPy 1.14.0 `series/tests/test_gruntz.py::test_gruntz_evaluation`
//! (BSD-3-Clause): the evaluation examples of Gruntz's thesis (pp. 122-123),
//! each `gruntz(e, x, oo)`, as `e.limit(x, to=infinity)`. Inputs are built
//! in setup; the measured region is the nineteen limits.

use verin::*;

use super::{symbol, text};
use crate::session::Session;

/// The test's items, in its order (8.1 to 8.20 without 8.4 and 8.18, which
/// are in the slow test, then "Another").
const ITEMS: [&str; 19] = [
    "exp(x)*(exp(1/x - exp(-x)) - exp(1/x))",
    "exp(x)*(exp(1/x + exp(-x) + exp(-x**2)) - exp(1/x - exp(-exp(x))))",
    "exp(exp(x - exp(-x))/(1 - 1/x)) - exp(exp(x))",
    "exp(exp(exp(x + exp(-x)))) / exp(exp(exp(x)))",
    "exp(exp(exp(x))) / exp(exp(exp(x - exp(-exp(x)))))",
    "exp(exp(exp(x))) / exp(exp(exp(x - exp(-exp(exp(x))))))",
    "exp(exp(x)) / exp(exp(x - exp(-exp(exp(x)))))",
    "log(x)**2 * exp(sqrt(log(x))*(log(log(x)))**2 * exp(sqrt(log(log(x))) * (log(log(log(x))))**3)) / sqrt(x)",
    "(x*log(x)*(log(x*exp(x) - x**2))**2) / (log(log(x**2 + 2*exp(exp(3*x**3*log(x))))))",
    "(exp(x*exp(-x)/(exp(-x) + exp(-2*x**2/(x + 1)))) - exp(x))/x",
    "(3**x + 5**x)**(1/x)",
    "x/log(x**(log(x**(log(2)/log(x)))))",
    "exp(exp(2*log(x**5 + x)*log(log(x)))) / exp(exp(10*log(x)*log(log(x))))",
    "exp(exp(5/2*x**(-5/7) + 21/8*x**(6/11) + 2*x**(-8) + 54/17*x**(49/45)))**8 / log(log(-log(4/3*x**(-5/14))))**(7/6)",
    "(exp(4*x*exp(-x)/(1/exp(x) + 1/exp(2*x**2/(x + 1)))) - exp(x)) / exp(x)**4",
    "exp(x*exp(-x)/(exp(-x) + exp(-2*x**2/(x + 1))))/exp(x)",
    "log(x)*(log(log(x) + log(log(x))) - log(log(x))) / (log(log(x) + log(log(log(x)))))",
    "exp((log(log(x + exp(log(x)*log(log(x)))))) / (log(log(log(exp(x) + x + log(x))))))",
    "exp(exp(exp(x + exp(-x)))) / exp(exp(x))",
];

/// Every limit of the test, printed and joined.
pub fn gruntz_evaluation(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let x = symbol(ctx, "x")?;
    let mut inputs = Vec::with_capacity(ITEMS.len());
    for item in ITEMS {
        inputs.push(ctx.parse(item, ParseOptions::default())?);
    }
    let infinity = ctx.parse("infinity", ParseOptions::default())?;
    let results = session.measure(|| {
        inputs
            .iter()
            .map(|&input| {
                let options = LimitOptions {
                    to: Some(infinity),
                    side: LimitSide::Both,
                    ..Default::default()
                };
                ctx.force(ctx.limit(input, x, options)?)
            })
            .collect::<Result<Vec<_>, Error>>()
    })?;
    let mut printed = Vec::with_capacity(results.len());
    for result in results {
        printed.push(text(ctx, result)?);
    }
    Ok(printed.join("; "))
}

pub(crate) fn programs() -> Vec<(String, crate::session::Program)> {
    vec![(
        "sympy-test:series/tests/test_gruntz.py::test_gruntz_evaluation".into(),
        gruntz_evaluation,
    )]
}

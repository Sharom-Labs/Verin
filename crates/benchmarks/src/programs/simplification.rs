//! The log-form simplification from SymPy 1.14.0's `test_issue_17141_slow`
//! (BSD-3-Clause). The explicit rewrite is setup, not part of the measured
//! simplify call.

use verin::*;

use super::text;
use crate::session::{Program, Session};

pub fn issue_17141_slow(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    // Principal arccos(1+i) = pi/2 + i log(sqrt(1-2i) - 1 + i).
    // See docs/design/simplify.md for the independent branch check.
    let rewritten = ctx.parse(
        "2^((pi + 2*I*log(-1 + sqrt(1 - 2*I) + I))^2/4)",
        ParseOptions::default(),
    )?;
    let result = session.measure(|| ctx.simplify(rewritten, SimplifyOptions::default()))?;
    text(ctx, result)
}

pub(crate) fn programs() -> Vec<(String, Program)> {
    vec![(
        "sympy-test:simplify/tests/test_simplify.py::test_issue_17141_slow".into(),
        issue_17141_slow,
    )]
}

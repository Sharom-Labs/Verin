//! Expansions in scales of comparable functions, oscillation, and integrals
//! with a large parameter.

mod checks;
mod expansions;
mod integrals;
mod oscillation;
mod special_functions;

use verin_calculus::asymptotics::{
    Answer, Approach, Expansion, Remainder, asymptotic_expansion, check,
};

use crate::engine::*;
use crate::support::{declare, parse, text, with_ctx};

/// Whether two values are equal by their canceled difference.
pub fn equal(ctx: &Ctx<'_>, a: Expr, b: Expr) -> bool {
    if a == b {
        return true;
    }
    let minus = ctx.multiply(parse(ctx, "-1"), b).unwrap();
    let difference = ctx.add(a, minus).unwrap();
    let zero = parse(ctx, "0");
    ["expand", "cancel"].iter().any(
        |form| match ctx.call_named(form, &[Value::Expr(difference)]) {
            Ok(Value::Expr(value)) => ctx.force(value).unwrap() == zero,
            _ => false,
        },
    )
}

/// The expansion of `input` in a real `x`.
pub fn expansion(ctx: &Ctx<'_>, input: &str, approach: Approach, count: usize) -> Answer {
    declare(ctx, &[("x", "Reals")]);
    let (e, x) = (parse(ctx, input), parse(ctx, "x"));
    asymptotic_expansion(ctx, e, x, approach, count).unwrap()
}

pub fn complete(answer: Answer) -> Expansion {
    match answer {
        Answer::Complete(expansion) => *expansion,
        other => panic!("not complete: {other:?}"),
    }
}

/// Checks the terms of `input` at infinity, each written as one expression,
/// and the remainder: `"0"` for none.
pub fn at_infinity(input: &str, terms: &[&str], remainder: &str) {
    with_ctx(|ctx| {
        let found = complete(expansion(ctx, input, Approach::Infinity, terms.len()));
        let mut products = Vec::new();
        for term in &found.terms {
            products.push(ctx.multiply(term.coefficient, term.monomial)?);
        }
        let printed: Vec<String> = products.iter().map(|e| text(ctx, *e)).collect();
        assert_eq!(products.len(), terms.len(), "{input}: {printed:?}");
        for (product, expected) in products.iter().zip(terms) {
            let expected = parse(ctx, expected);
            assert!(equal(ctx, *product, expected), "{input}: {printed:?}");
        }
        match found.remainder {
            Remainder::Zero => assert_eq!(remainder, "0", "{input}"),
            Remainder::BigO(e) => {
                assert!(
                    equal(ctx, e, parse(ctx, remainder)),
                    "{input}: O({})",
                    text(ctx, e)
                );
            }
            Remainder::LittleO(_) => panic!("{input}: more terms were asked for"),
        }
        Ok(())
    });
}

/// That no expansion is claimed.
pub fn refused(input: &str) {
    with_ctx(|ctx| {
        let answer = expansion(ctx, input, Approach::Infinity, 3);
        assert!(
            matches!(answer, Answer::Incomplete { .. }),
            "{input}: {answer:?}"
        );
        Ok(())
    });
}

/// The verdict of the independent reader on the expansion of `input`.
pub fn verdict(input: &str, count: usize) -> check::Verdict {
    with_ctx(|ctx| {
        let found = complete(expansion(ctx, input, Approach::Infinity, count));
        check::verify(ctx, &found.certificate)
    })
}

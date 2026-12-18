//! Each relation builder constructs its built-in condition, undecided.

use verin_api::*;
use verin_kernel::*;

use crate::support::*;

#[test]
fn each_relation_builds_its_condition() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        let built = [
            (
                ctx.not_equal_to(x, y, NotEqualToOptions::default())?,
                BuiltinFunction::NotEqual,
            ),
            (
                ctx.less_than(x, y, LessThanOptions::default())?,
                BuiltinFunction::Less,
            ),
            (
                ctx.less_than_or_equal_to(x, y, LessThanOrEqualToOptions::default())?,
                BuiltinFunction::LessOrEqual,
            ),
            (
                ctx.greater_than(x, y, GreaterThanOptions::default())?,
                BuiltinFunction::Greater,
            ),
            (
                ctx.greater_than_or_equal_to(x, y, GreaterThanOrEqualToOptions::default())?,
                BuiltinFunction::GreaterOrEqual,
            ),
        ];
        for (condition, function) in built {
            assert_eq!(condition, relation(ctx, function, x, y));
        }
        let reals = set(ctx, "Reals");
        let member = ctx.element_of(x, reals, ElementOfOptions::default())?;
        assert_eq!(member, relation(ctx, BuiltinFunction::Element, x, reals));
        let premise = ctx.less_than(x, y, LessThanOptions::default())?;
        let conclusion = ctx.not_equal_to(x, y, NotEqualToOptions::default())?;
        let implication = ctx.implies(premise, conclusion, ImpliesOptions::default())?;
        assert_eq!(
            implication,
            relation(ctx, BuiltinFunction::Implies, premise, conclusion)
        );
        Ok(())
    });
}

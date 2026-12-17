use super::*;

pub(super) struct Generator(pub(super) u64);
impl Generator {
    pub(super) fn next(&mut self, bound: i64) -> i64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1);
        (self.0 >> 32) as i64 % bound
    }
}

#[test]
#[ignore = "slow: seeded property sweep"]
fn order_grouping_and_reconstruction() {
    with_context(|ctx| {
        let mut generator = Generator(0xceda);
        let variables = [symbol(ctx, "x"), symbol(ctx, "y"), symbol(ctx, "z")];
        for _ in 0..64 {
            let mut terms = Vec::new();
            let mut sum = integer(ctx, 0);
            let mut product = integer(ctx, 1);
            for _ in 0..6 {
                let variable = variables[generator.next(3) as usize];
                let coefficient = fraction(ctx, generator.next(11) - 5, generator.next(5) + 1);
                let term = ctx.multiply(coefficient, variable)?;
                terms.push(term);
                sum = ctx.add(sum, term)?;
                product = ctx.multiply(product, term)?;
            }
            terms.reverse();
            for (function, built) in [
                (BuiltinFunction::Add, sum),
                (BuiltinFunction::Multiply, product),
            ] {
                assert_eq!(ctx.construct_builtin(function, &terms)?, built);
                if let NodeView::Call {
                    function,
                    arguments,
                } = ctx.view(built)?
                {
                    assert_eq!(ctx.construct(function, arguments)?, built);
                }
            }
        }
        Ok(())
    });
}

// An interpreter for the exact fragment, independent of construction. None
// means that a guard excludes the point, never an ignored evaluation error.
pub(super) fn evaluate(
    ctx: &Ctx<'_>,
    expression: Expr,
    x: Expr,
    point: &Rational,
) -> Option<Rational> {
    let run = ctx.run();
    let at = |argument| evaluate(ctx, argument, x, point).unwrap();
    Some(match ctx.view(expression).unwrap() {
        NodeView::Integer(number) => Rational::from_integer(number.clone()),
        NodeView::Rational(number) => number.clone(),
        NodeView::Symbol(_) => {
            assert_eq!(expression, x);
            point.clone()
        }
        NodeView::Guarded { value, conditions } => {
            for &condition in conditions {
                let sides = arguments(ctx, condition, BuiltinFunction::NotEqual);
                if at(sides[0]) == at(sides[1]) {
                    return None;
                }
            }
            at(value)
        }
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Power.id() => {
            let exponent = at(arguments[1]);
            assert!(exponent.is_integer());
            at(arguments[0])
                .power(exponent.numerator().to_i64().unwrap(), run)
                .unwrap()
        }
        NodeView::Call {
            function,
            arguments,
        } => {
            let mut value = at(arguments[0]);
            for &argument in &arguments[1..] {
                value = if function == BuiltinFunction::Add.id() {
                    value.add(&at(argument), run)
                } else {
                    assert_eq!(function, BuiltinFunction::Multiply.id());
                    value.multiply(&at(argument), run)
                }
                .unwrap();
            }
            value
        }
        _ => panic!("unexpected value"),
    })
}

#[test]
#[ignore = "slow: seeded property sweep"]
fn exact_values_and_guard_domain_survive_cancellation() {
    with_context(|ctx| {
        let mut generator = Generator(0xdecaf);
        let x = symbol(ctx, "x");
        let zero = Rational::from_integer(Integer::ZERO);
        let run = ctx.run();
        for _ in 0..64 {
            let denominator = generator.next(4) + 1;
            let numerator = denominator + generator.next(4);
            let first = fraction(ctx, generator.next(15) - 7, generator.next(5) + 1);
            let second = fraction(ctx, generator.next(15) - 7, generator.next(5) + 1);
            let quotient = ctx.multiply(
                ctx.power(x, integer(ctx, numerator))?,
                ctx.power(x, integer(ctx, -denominator))?,
            )?;
            let built = ctx.add(
                ctx.multiply(first, quotient)?,
                ctx.multiply(second, quotient)?,
            )?;
            assert_eq!(evaluate(ctx, built, x, &zero), None);
            let point = Rational::new(
                Integer::from_i64(
                    (generator.next(12) + 1) * if generator.next(2) == 0 { 1 } else { -1 },
                ),
                Integer::from_i64(generator.next(9) + 1),
                run,
            )?;
            let mut original = Rational::from_integer(Integer::ONE);
            for _ in 0..numerator {
                original = original.multiply(&point, run)?;
            }
            let reciprocal = point.reciprocal()?;
            for _ in 0..denominator {
                original = original.multiply(&reciprocal, run)?;
            }
            let left = original.multiply(&evaluate(ctx, first, x, &point).unwrap(), run)?;
            let right = original.multiply(&evaluate(ctx, second, x, &point).unwrap(), run)?;
            assert_eq!(
                evaluate(ctx, built, x, &point),
                Some(left.add(&right, run)?)
            );
        }
        Ok(())
    });
}

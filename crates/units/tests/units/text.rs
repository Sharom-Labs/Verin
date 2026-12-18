//! Printing and parsing quantities: the one-line form puts units in
//! brackets, the approved text syntax, so it parses back.

use verin_kernel::*;
use verin_printing::Form;

use crate::support::*;

fn newton(ctx: &Ctx<'_>) -> Expr {
    let s = unit(ctx, "s");
    product(
        ctx,
        &[
            unit(ctx, "kg"),
            unit(ctx, "m"),
            ctx.power(s, int(ctx, -2)).unwrap(),
        ],
    )
    .unwrap()
}

#[test]
fn quantities_print_with_units_in_brackets() {
    with_ctx(|ctx| {
        let force = ctx.multiply(int(ctx, 3), newton(ctx))?;
        assert_eq!(text(ctx, force, Form::OneLine), "3 [m·kg/s²]");
        assert_eq!(text(ctx, unit(ctx, "km"), Form::OneLine), "[km]");
        let per_second = ctx.power(unit(ctx, "s"), int(ctx, -1))?;
        assert_eq!(text(ctx, per_second, Form::OneLine), "[1/s]");
        let x = quantity(ctx, "x", "length")?;
        let half = ctx.multiply(fraction(ctx, -1, 2), unit(ctx, "μm"))?;
        let sum = ctx.add(x, half)?;
        assert_eq!(text(ctx, sum, Form::OneLine), "x - 1/2 [μm]");
        Ok(())
    });
}

#[test]
fn code_and_latex_forms_name_units() {
    with_ctx(|ctx| {
        let force = ctx.multiply(int(ctx, 3), newton(ctx))?;
        assert_eq!(
            text(ctx, force, Form::Code),
            "3*units.si.m*units.si.kg/units.si.s**2"
        );
        assert!(text(ctx, force, Form::Latex).contains("\\mathrm{kg}"));
        Ok(())
    });
}

#[test]
fn the_bracket_syntax_reads_units_only() {
    with_ctx(|ctx| {
        // A symbol called m does not hide the metre inside brackets.
        let m = ctx.symbol("m", SymbolOptions::default())?;
        let parsed = parse(ctx, "3 [kg m/s^2]")?;
        assert_eq!(parsed, ctx.multiply(int(ctx, 3), newton(ctx))?);
        assert_eq!(parse(ctx, "m [m]")?, ctx.multiply(m, unit(ctx, "m"))?);
        assert_eq!(parse(ctx, "[kg·m/s²]")?, newton(ctx));
        let error = parse(ctx, "2 [meter]").unwrap_err();
        assert!(
            error.message.contains("not an SI unit"),
            "{}",
            error.message
        );
        assert!(parse(ctx, "2 [kg").is_err());
        Ok(())
    });
}

#[test]
fn the_one_line_form_parses_back() {
    with_ctx(|ctx| {
        let mut random = Random::new(3);
        let names = ["m", "kg", "s", "km", "μs", "J", "degree", "L", "ohm", "mol"];
        let x = quantity(ctx, "x", "length")?;
        for _ in 0..10 {
            let mut factors = vec![int(ctx, random.below(19) as i64 - 9)];
            for _ in 0..1 + random.below(3) {
                let name = names[random.below(names.len() as u64) as usize];
                let power = random.exponent();
                factors.push(ctx.power(unit(ctx, name), int(ctx, power.into()))?);
            }
            let value = product(ctx, &factors)?;
            let printed = text(ctx, value, Form::OneLine);
            assert_eq!(parse(ctx, &printed)?, value, "{printed}");
        }
        let sum = ctx.add(x, ctx.multiply(int(ctx, 3), unit(ctx, "km"))?)?;
        let printed = text(ctx, sum, Form::OneLine);
        assert_eq!(parse(ctx, &printed)?, sum, "{printed}");
        Ok(())
    });
}

//! The printed form of a series parses back to the same value:
//! `Expression.parse(str(s)) == s` for every point and side, and the
//! remainder `O(...)` is read only where it is printed.

use crate::engine::*;

use super::series;
use crate::support::{parse, text, with_ctx, with_plain_ctx};

/// `s` printed, then parsed: the same value, and the same text again.
fn assert_round_trip(ctx: &Ctx<'_>, s: Expr) {
    let printed = text(ctx, s);
    let again = ctx
        .parse(&printed, ParseOptions::default())
        .unwrap_or_else(|error| panic!("{printed}: {error:?}"));
    assert_eq!(text(ctx, again), printed);
    assert_eq!(again, s, "{printed}");
}

fn assert_expansions_read_back(cases: &[(&str, &str, &str, SeriesExpansionSide)]) {
    with_ctx(|ctx| {
        for &(input, at, up_to, side) in cases {
            assert_round_trip(ctx, series(ctx, input, at, up_to, side)?);
        }
        Ok(())
    });
}

#[test]
fn taylor_series_read_back() {
    use SeriesExpansionSide::Both;
    assert_expansions_read_back(&[
        ("exp(x)", "0", "4", Both),
        ("1/(1 - x)", "1/2", "3", Both),
        ("log(x)", "1", "3", Both),
    ]);
}

#[test]
fn laurent_series_and_parameters_read_back() {
    use SeriesExpansionSide::Both;
    assert_expansions_read_back(&[
        ("sin(x)/x^3", "0", "2", Both),
        ("sin(a*x + b)", "0", "2", Both),
        ("x", "0", "-1", Both),
    ]);
}

#[test]
fn one_sided_series_of_roots_read_back() {
    use SeriesExpansionSide::{Left, Right};
    assert_expansions_read_back(&[
        ("sqrt(x)*(1 + x)", "0", "3/2", Right),
        ("sqrt(1 - x)", "1", "3/2", Left),
    ]);
}

#[test]
fn a_one_sided_series_of_a_logarithm_reads_back() {
    use SeriesExpansionSide::Left;
    assert_expansions_read_back(&[("log(1 + x)", "0", "2", Left)]);
}

#[test]
fn log_and_puiseux_series_read_back() {
    use SeriesExpansionSide::Right;
    assert_expansions_read_back(&[
        ("log(x) + x", "0", "2", Right),
        ("tan(x^(2/5) + x^(2/3) + x)", "0", "29/15", Right),
    ]);
}

#[test]
fn symbolic_points_and_guarded_series_read_back() {
    use SeriesExpansionSide::Both;
    assert_expansions_read_back(&[("exp(x)", "b", "2", Both), ("1/(a + x)", "0", "1", Both)]);
}

#[test]
fn series_at_infinity_are_read_from_their_approach() {
    with_ctx(|ctx| {
        let s = parse(ctx, "1 + 1/x + O(1/x², x → ∞)");
        assert_eq!(text(ctx, s), "1 + 1/x + O(1/x², x → ∞)");
        assert_round_trip(ctx, s);
        let s = parse(ctx, "2 - 1/x + O(1/x², x → -∞)");
        assert_round_trip(ctx, s);
        Ok(())
    });
}

#[test]
fn written_remainders_are_canonical() {
    with_ctx(|ctx| {
        // Terms past the remainder are absorbed; a bare remainder is a
        // series with no known terms.
        let s = parse(ctx, "x + x^5 + O(x^3)");
        assert_eq!(text(ctx, s), "x + O(x³)");
        let s = parse(ctx, "O(x^2)");
        assert_eq!(text(ctx, s), "O(x²)");
        let expanded = series(ctx, "sin(x)", "0", "2", SeriesExpansionSide::Both)?;
        assert_eq!(parse(ctx, "x + O(x^3)"), expanded);
        Ok(())
    });
}

#[test]
fn a_remainder_anywhere_but_a_whole_term_raises() {
    with_ctx(|ctx| {
        for misplaced in [
            "sin(x + O(x^2))",
            "2*O(x^2)",
            "x - O(x^2)",
            "(x + O(x^2))",
            "x^O(x)",
        ] {
            let error = ctx.parse(misplaced, ParseOptions::default()).unwrap_err();
            assert!(
                error.message.contains("last term"),
                "{misplaced}: {}",
                error.message
            );
        }
        // Where the remainder does not say where the expansion is.
        assert!(
            ctx.parse("1 + O((x - b)^2)", ParseOptions::default())
                .is_err()
        );
        // A symbol named O is applied as before.
        let o = ctx.symbol("O", SymbolOptions::default())?;
        let applied = parse(ctx, "O(x)");
        assert_eq!(applied, ctx.apply(o, &[parse(ctx, "x")])?);
        Ok(())
    });
}

/// A small deterministic generator (xorshift).
struct Random(u64);

impl Random {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }

    fn expression(&mut self, depth: u32) -> String {
        if depth == 0 || self.below(4) == 0 {
            return match self.below(4) {
                0 => format!("{}", self.below(5) as i64 - 2),
                1 => "a".into(),
                _ => "x".into(),
            };
        }
        let a = self.expression(depth - 1);
        match self.below(8) {
            0 | 1 => format!("({a}) + ({})", self.expression(depth - 1)),
            2 | 3 => format!("({a})*({})", self.expression(depth - 1)),
            4 => format!("exp({a})"),
            5 => format!("sin({a})"),
            6 => format!("cos({a})"),
            _ => format!("1/(2 + {a})"),
        }
    }
}

#[test]
#[ignore = "slow: property test over random expansions"]
fn random_series_read_back() {
    let mut random = Random(0x005e_71e5);
    with_plain_ctx(|ctx| {
        let mut checked = 0;
        for _ in 0..200 {
            let input = random.expression(3);
            if ctx.parse(&input, ParseOptions::default()).is_err() {
                continue;
            }
            let at = ["0", "1", "-1/2"][random.below(3) as usize];
            let side = [
                SeriesExpansionSide::Both,
                SeriesExpansionSide::Left,
                SeriesExpansionSide::Right,
            ][random.below(3) as usize];
            let up_to = format!("{}", random.below(5));
            // Inputs undefined at the point raise; skip them.
            let Ok(s) = series(ctx, &input, at, &up_to, side) else {
                continue;
            };
            assert_round_trip(ctx, s);
            checked += 1;
        }
        assert!(checked >= 100, "only {checked} expansions");
        Ok(())
    });
}

#[test]
fn expansions_at_infinity_from_the_api() {
    use SeriesExpansionSide::{Both, Left};
    with_ctx(|ctx| {
        let s = series(ctx, "x/(x + 1)", "∞", "2", Both)?;
        assert_eq!(text(ctx, s), "1 - 1/x + 1/x² + O(1/x³, x → ∞)");
        assert_round_trip(ctx, s);
        let s = series(ctx, "x/(x + 1)", "-infinity", "1", Both)?;
        assert_eq!(text(ctx, s), "1 - 1/x + O(1/x², x → -∞)");
        assert_round_trip(ctx, s);
        assert!(series(ctx, "1/x", "complex_infinity", "2", Both).is_err());
        assert!(series(ctx, "1/x", "∞", "2", Left).is_err());
        Ok(())
    });
}

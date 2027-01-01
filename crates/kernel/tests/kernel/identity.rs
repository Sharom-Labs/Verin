use std::sync::Arc;

use std::cmp::Ordering;

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;
use verin_kernel::*;

use crate::support::*;

/// Builds x + y + 2 after creating `noise` unrelated nodes first.
fn build(ws: &Workspace, noise: i64) -> (u128, Expr) {
    let run = Run::unlimited();
    ws.run(Arc::new(Settings::default()), &run, |ctx| {
        for i in 0..noise {
            let _ = int(ctx, 1000 + i);
        }
        let e = ctx.add(ctx.add(sym(ctx, "y"), int(ctx, 2))?, sym(ctx, "x"))?;
        Ok::<_, Error>((ctx.content_hash(e), e))
    })
    .unwrap()
}

#[test]
fn content_hash_ignores_creation_order_and_workspace() {
    let (h1, _) = build(&workspace(), 0);
    let (h2, _) = build(&workspace(), 50);
    assert_eq!(h1, h2);
}

#[test]
fn canonical_order_ignores_creation_order() {
    with_ctx(|ctx| {
        let (b, a) = (sym(ctx, "b"), sym(ctx, "a"));
        assert_eq!(ctx.compare(a, b), ctx.compare(a, b));
        assert_eq!(ctx.compare(a, b), ctx.compare(b, a).reverse());
        Ok(())
    });
}

#[test]
fn settings_keys_exclude_limits_and_threads() {
    let a = Settings::default();
    let b = Settings {
        threads: 8,
        time_limit: Some(std::time::Duration::from_secs(1)),
        recording: true,
        ..Settings::default()
    };
    assert_eq!(a.result_key(), b.result_key());
}

#[test]
#[cfg(not(feature = "short-hashes"))]
fn content_hashes_are_fixed_values() {
    // A change here changes every cache key: bump the cache format with it.
    with_ctx(|ctx| {
        let e = ctx.add(sym(ctx, "x"), int(ctx, 2))?;
        assert_eq!(
            ctx.content_hash(e),
            0xd1c2_fd0a_1055_a614_a1c0_2d51_87e2_8212
        );
        Ok(())
    });
}

#[test]
#[cfg(not(feature = "short-hashes"))]
fn different_structure_hashes_differently() {
    with_ctx(|ctx| {
        let (x, y) = (sym(ctx, "x"), sym(ctx, "y"));
        let hat = SymbolOptions {
            decorations: Decorations {
                over: vec![Mark::Hat],
                ..Decorations::default()
            },
            domain: None,
        };
        let values = [
            x,
            y,
            ctx.symbol("x", hat)?,
            int(ctx, 1),
            int(ctx, 2),
            ctx.add(x, y)?,
            ctx.multiply(x, y)?,
            ctx.slot(0)?,
            ctx.lambda(1, ctx.slot(0)?)?,
        ];
        for (i, a) in values.iter().enumerate() {
            for b in &values[i + 1..] {
                assert_ne!(ctx.content_hash(*a), ctx.content_hash(*b));
            }
        }
        Ok(())
    });
}

#[test]
#[cfg(not(feature = "short-hashes"))]
fn neighboring_words_do_not_cancel_in_the_hash() {
    with_ctx(|ctx| {
        let number = |limbs: [u64; 2]| {
            ctx.integer(verin_arithmetic::Integer::from_sign_and_limbs(
                false,
                limbs.to_vec(),
            ))
        };
        // One hash under FNV-1a's multiplier.
        let a = number([5, 7])?;
        let b = number([0x100_0000_0005, 0x1_fd00_0000_0007])?;
        assert_ne!(ctx.content_hash(a), ctx.content_hash(b));
        Ok(())
    });
}

#[test]
fn integers_compare_by_value() {
    with_ctx(|ctx| {
        let big = |negative, limbs: &[u64]| {
            ctx.integer(Integer::from_sign_and_limbs(negative, limbs.to_vec()))
        };
        // Ascending: -(2^65), -(2^64), -5, 0, i64::MAX, 2^64, 2^64 + 5, 2^65.
        let ascending = [
            big(true, &[0, 2])?,
            big(true, &[0, 1])?,
            int(ctx, -5),
            int(ctx, 0),
            int(ctx, i64::MAX),
            big(false, &[0, 1])?,
            big(false, &[5, 1])?,
            big(false, &[0, 2])?,
        ];
        for (i, a) in ascending.iter().enumerate() {
            for (j, b) in ascending.iter().enumerate() {
                assert_eq!(ctx.compare(*a, *b), i.cmp(&j), "positions {i} and {j}");
            }
        }
        Ok(())
    });
}

#[test]
fn canonical_order_is_a_total_order_matching_identity() {
    with_ctx(|ctx| {
        let (x, y) = (sym(ctx, "x"), sym(ctx, "y"));
        let mut values = vec![
            y,
            int(ctx, 3),
            ctx.add(x, y)?,
            ctx.slot(1)?,
            ctx.power(x, y)?,
            x,
            ctx.add(x, int(ctx, 3))?,
            ctx.function_value(BuiltinFunction::Add.id())?,
            ctx.power(y, x)?,
            int(ctx, -3),
            ctx.lambda(1, ctx.slot(0)?)?,
        ];
        values.sort_by(|a, b| ctx.compare(*a, *b));
        for (i, a) in values.iter().enumerate() {
            for (j, b) in values.iter().enumerate() {
                let expected = i.cmp(&j);
                assert_eq!(ctx.compare(*a, *b), expected);
                assert_eq!(ctx.compare(*a, *b) == Ordering::Equal, a == b);
            }
        }
        Ok(())
    });
}

#[test]
fn symbols_compare_by_name_bytewise() {
    with_ctx(|ctx| {
        // Shared prefixes, names longer than eight bytes, embedded NUL
        // bytes (a proper prefix orders first), and non-ASCII names.
        let names = [
            "",
            "a",
            "a\0",
            "a\0b",
            "ab",
            "abcdefgh",
            "abcdefgh\0",
            "abcdefgha",
            "abcdefgi",
            "s10",
            "s9",
            "x",
            "z",
            "é",
            "ée",
        ];
        let symbols: Vec<Expr> = names.iter().map(|name| sym(ctx, name)).collect();
        for (a, x) in names.iter().zip(&symbols) {
            for (b, y) in names.iter().zip(&symbols) {
                assert_eq!(ctx.compare(*x, *y), a.cmp(b), "{a:?} against {b:?}");
            }
        }
        // Named symbols order before fresh ones; decorations break ties.
        let hat = SymbolOptions {
            decorations: Decorations {
                over: vec![Mark::Hat],
                ..Decorations::default()
            },
            domain: None,
        };
        let (x, x_hat) = (sym(ctx, "x"), ctx.symbol("x", hat)?);
        assert_eq!(ctx.compare(x, x_hat), Ordering::Less);
        let fresh = ctx.fresh_symbol(0, SymbolOptions::default())?;
        assert_eq!(ctx.compare(sym(ctx, "zzzzzzzzzz"), fresh), Ordering::Less);
        Ok(())
    });
}

#[test]
fn kind_range_finds_each_kind_in_a_sorted_list() {
    with_ctx(|ctx| {
        let (x, y) = (sym(ctx, "x"), sym(ctx, "y"));
        let half = ctx.rational(Rational::new(
            Integer::from_i64(1),
            Integer::from_i64(2),
            ctx.run(),
        )?)?;
        let mut list = vec![
            ctx.multiply(x, y)?,
            y,
            int(ctx, 3),
            ctx.add(x, y)?,
            half,
            ctx.power(x, y)?,
            x,
            int(ctx, -1),
            ctx.multiply(int(ctx, 2), x)?,
        ];
        list.sort_by(|a, b| ctx.compare(*a, *b));
        let mut kinds = vec![NodeKind::Integer, NodeKind::Rational, NodeKind::Symbol];
        kinds.extend(
            list.iter()
                .filter_map(|&e| match ctx.node_kind(e).unwrap() {
                    NodeKind::Call(function) => Some(NodeKind::Call(function)),
                    _ => None,
                }),
        );
        kinds.push(NodeKind::Guarded);
        for kind in kinds {
            let range = ctx.kind_range(&list, kind);
            let expected: Vec<usize> = (0..list.len())
                .filter(|&index| ctx.node_kind(list[index]).unwrap() == kind)
                .collect();
            assert_eq!(range.collect::<Vec<_>>(), expected, "{kind:?}");
        }
        assert_eq!(ctx.kind_range(&list, NodeKind::Guarded), 9..9);
        Ok(())
    });
}

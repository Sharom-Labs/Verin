//! Property tests over seeded random expressions with shared parts:
//! lifting round-trips exactly, free symbols of a substitution, and
//! operation-count additivity.

use cedar_kernel::*;
use cedar_rewriting::{free_symbols, lift_repeated, operation_count, substitute};

use super::tuple;
use crate::support::*;

const SYMBOLS: &[&str] = &["x", "y", "z", "w"];

/// A random expression built from a pool of earlier parts, so parts are
/// shared (as in real large expressions).
fn random_expression(ctx: &Ctx<'_>, generator: &mut Generator, size: usize) -> Expr {
    let mut pool: Vec<Expr> = SYMBOLS.iter().map(|name| symbol(ctx, name)).collect();
    pool.push(int(ctx, 2));
    pool.push(int(ctx, -1));
    let pick = |generator: &mut Generator, pool: &[Expr]| {
        pool[generator.below(pool.len() as u64) as usize]
    };
    for _ in 0..size {
        let arguments: Vec<Expr> = (0..2 + generator.below(3))
            .map(|_| pick(generator, &pool))
            .collect();
        let made = match generator.below(5) {
            0 | 1 => ctx.construct_builtin(BuiltinFunction::Add, &arguments),
            2 => ctx.construct_builtin(BuiltinFunction::Multiply, &arguments),
            3 => Ok(call(ctx, "f", &arguments[..1])),
            _ => Ok(call(ctx, "g", &arguments[..2])),
        };
        // Construction may refuse (a power of zero, say); skip those.
        if let Ok(e) = made
            && !matches!(ctx.view(e).unwrap(), NodeView::Guarded { .. })
        {
            pool.push(e);
        }
    }
    let last: Vec<Expr> = pool[pool.len().saturating_sub(4)..].to_vec();
    tuple(ctx, &last)
}

fn check_round_trip(seed: u64, size: usize) {
    with_ctx(|ctx| {
        let mut generator = Generator::new(seed);
        let e = random_expression(ctx, &mut generator, size);
        let lifted = lift_repeated(ctx, e)?;
        // Each value in the input's symbols: earlier definitions put in.
        let mut expanded: Vec<(Expr, Expr)> = Vec::new();
        for (index, &(symbol, value)) in lifted.definitions.iter().enumerate() {
            // Each value uses only earlier symbols.
            let later: Vec<Expr> = lifted.definitions[index..].iter().map(|d| d.0).collect();
            let used = free_symbols(ctx, value)?;
            assert!(later.iter().all(|s| !used.contains(s)), "seed {seed}");
            expanded.push((symbol, substitute(ctx, value, &expanded)?));
        }
        let back = substitute(ctx, lifted.expression, &expanded)?;
        assert_eq!(back, e, "seed {seed}");
        Ok(())
    });
}

fn check_substitution(seed: u64, size: usize) {
    with_ctx(|ctx| {
        let mut generator = Generator::new(seed);
        let e = random_expression(ctx, &mut generator, size);
        let value = random_expression(ctx, &mut generator, 3);
        let x = symbol(ctx, "x");
        let result = substitute(ctx, e, &[(x, value)])?;
        let before = free_symbols(ctx, e)?;
        let inserted = free_symbols(ctx, value)?;
        for symbol in free_symbols(ctx, result)? {
            let from_value = before.contains(&x) && inserted.contains(&symbol);
            assert!(
                from_value || (symbol != x && before.contains(&symbol)),
                "seed {seed}"
            );
        }
        Ok(())
    });
}

fn check_additivity(seed: u64, size: usize) {
    with_ctx(|ctx| {
        let mut generator = Generator::new(seed);
        let a = random_expression(ctx, &mut generator, size);
        let b = random_expression(ctx, &mut generator, size);
        let count = |e: Expr| operation_count(ctx, e, false).unwrap().to_i64().unwrap();
        let unique = |e: Expr| operation_count(ctx, e, true).unwrap().to_i64().unwrap();
        assert_eq!(count(call(ctx, "g", &[a, b])), 1 + count(a) + count(b));
        assert_eq!(count(tuple(ctx, &[a, b])), count(a) + count(b));
        assert!(unique(a) <= count(a));
        Ok(())
    });
}

#[test]
fn lifting_round_trips() {
    check_round_trip(1, 12);
}

#[test]
fn free_symbols_of_a_substitution() {
    check_substitution(1, 10);
}

#[test]
fn operation_counts_add_up() {
    check_additivity(1, 8);
}

#[test]
#[ignore = "slow: seeded property sweep"]
fn structural_properties_sweep() {
    for seed in 0..300 {
        check_round_trip(seed, 40);
        check_substitution(seed, 30);
        check_additivity(seed, 20);
    }
}

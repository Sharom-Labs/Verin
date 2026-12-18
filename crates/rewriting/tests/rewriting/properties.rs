//! Property tests over seeded random expressions: matches are sound, AC
//! matching finds every match, and the decision tree agrees with linear
//! trial.

use verin_kernel::*;

use crate::support::*;

const SYMBOLS: &[&str] = &["x", "y", "z"];

fn random_expression(ctx: &Ctx<'_>, generator: &mut Generator, depth: u32) -> Expr {
    let leaf = depth == 0 || generator.below(3) == 0;
    if leaf {
        return match generator.below(4) {
            0 => int(ctx, generator.below(5) as i64 - 2),
            _ => symbol(ctx, SYMBOLS[generator.below(3) as usize]),
        };
    }
    let child = |generator: &mut Generator| random_expression(ctx, generator, depth - 1);
    match generator.below(6) {
        0 => {
            let a = child(generator);
            call(ctx, "f", &[a])
        }
        1 => {
            let (a, b) = (child(generator), child(generator));
            call(ctx, "g", &[a, b])
        }
        2 | 3 => {
            let items: Vec<Expr> = (0..2 + generator.below(2))
                .map(|_| child(generator))
                .collect();
            add(ctx, &items)
        }
        4 => {
            let items: Vec<Expr> = (0..2 + generator.below(2))
                .map(|_| child(generator))
                .collect();
            multiply(ctx, &items)
        }
        _ => {
            let base = symbol(ctx, SYMBOLS[generator.below(3) as usize]);
            power(ctx, base, int(ctx, 2 + generator.below(2) as i64))
        }
    }
}

/// `e` with some provably complex parts replaced by placeholders (equal
/// parts by one placeholder), so the original parts are a witness match.
fn generalize(
    ctx: &Ctx<'_>,
    generator: &mut Generator,
    e: Expr,
    names: &mut Vec<(Expr, Expr)>,
) -> Expr {
    let complex = ctx
        .facts(e)
        .unwrap()
        .domain
        .standard
        .contains(StandardDomain::COMPLEXES);
    if complex && generator.below(3) == 0 {
        if let Some(&(_, p)) = names.iter().find(|(part, _)| *part == e) {
            return p;
        }
        let p = placeholder(ctx, &format!("p{}", names.len()));
        names.push((e, p));
        return p;
    }
    match ctx.view(e).unwrap() {
        NodeView::Call {
            function,
            arguments,
        } => {
            let new: Vec<Expr> = arguments
                .iter()
                .map(|&argument| generalize(ctx, generator, argument, names))
                .collect();
            ctx.construct(function, &new).unwrap()
        }
        _ => e,
    }
}

fn check_soundness(seed: u64, cases: usize) {
    with_ctx(|ctx| {
        let mut generator = Generator::new(seed);
        for _ in 0..cases {
            let subject = random_expression(ctx, &mut generator, 3);
            let pattern = generalize(ctx, &mut generator, subject, &mut Vec::new());
            let rules = rule_set(ctx, &[rule(ctx, pattern, pattern)]);
            let found = rules.matches(ctx, 0, subject, 50)?;
            assert!(!found.is_empty(), "the witness match was missed");
            for bindings in found {
                assert_eq!(rules.instantiate_pattern(ctx, 0, &bindings)?, subject);
            }
        }
        Ok(())
    });
}

#[test]
fn matches_rebuild_the_subject() {
    check_soundness(1, 4);
}

#[test]
#[ignore = "slow: seeded property sweep"]
fn matches_rebuild_the_subject_sweep() {
    for seed in 0..200 {
        check_soundness(seed, 20);
    }
}

/// Two placeholders split `n` distinct terms in `2^n - 2` ways, three in
/// `3^n - 3 * 2^n + 3` (surjections).
fn check_splits(sizes: std::ops::RangeInclusive<usize>) {
    with_ctx(|ctx| {
        let (a, b, c) = (
            placeholder(ctx, "a"),
            placeholder(ctx, "b"),
            placeholder(ctx, "c"),
        );
        let names = ["s", "t", "u", "v", "w", "x"];
        for n in sizes {
            let terms: Vec<Expr> = names[..n].iter().map(|name| symbol(ctx, name)).collect();
            let sum = add(ctx, &terms);
            let two = all_matches(ctx, add(ctx, &[a, b]), sum, 1000).len();
            assert_eq!(two, (1 << n) - 2);
            let three = all_matches(ctx, add(ctx, &[a, b, c]), sum, 1000).len();
            let expected = 3usize.pow(n as u32) + 3 - 3 * (1 << n);
            assert_eq!(three, expected, "{n} terms");
        }
        Ok(())
    });
}

#[test]
fn associative_commutative_matching_finds_every_split() {
    check_splits(2..=3);
}

#[test]
#[ignore = "slow: enumerates hundreds of matches"]
fn associative_commutative_matching_finds_every_split_of_larger_sums() {
    check_splits(4..=6);
}

#[test]
fn ordered_associative_splits_are_complete_and_rebuild_the_subject() {
    with_ctx(|ctx| {
        let (a, b) = (placeholder(ctx, "a"), placeholder(ctx, "b"));
        let pattern = call(ctx, "chain", &[a, b]);
        let rules = rule_set(ctx, &[rule(ctx, pattern, a)]);
        let items = ["p", "q", "r", "s", "t", "u"].map(|name| symbol(ctx, name));
        for n in 2..=items.len() {
            let subject = call(ctx, "chain", &items[..n]);
            let matches = rules.matches(ctx, 0, subject, n)?;
            // Every cut between adjacent arguments gives exactly one match.
            assert_eq!(matches.len(), n - 1);
            for bindings in matches {
                assert_eq!(rules.instantiate_pattern(ctx, 0, &bindings)?, subject);
            }
            // The indexed matcher must not discard calls of different arity.
            let result = rules.rewrite(ctx, subject)?;
            assert!(result.is_some());
            assert_eq!(result, rules.rewrite_linear(ctx, subject)?);
        }
        Ok(())
    });
}

fn check_tree(seed: u64, subjects: usize) {
    with_ctx(|ctx| {
        let mut generator = Generator::new(seed);
        let mut rules = Vec::new();
        for index in 0..12 {
            let source = random_expression(ctx, &mut generator, 2);
            let pattern = generalize(ctx, &mut generator, source, &mut Vec::new());
            rules.push(rule(ctx, pattern, int(ctx, index)));
        }
        let set = rule_set(ctx, &rules);
        for _ in 0..subjects {
            let subject = random_expression(ctx, &mut generator, 2);
            assert_eq!(
                set.rewrite(ctx, subject)?,
                set.rewrite_linear(ctx, subject)?
            );
        }
        Ok(())
    });
}

#[test]
fn the_tree_gives_the_first_match_of_linear_trial() {
    check_tree(7, 8);
}

#[test]
#[ignore = "slow: seeded property sweep"]
fn the_tree_gives_the_first_match_of_linear_trial_sweep() {
    for seed in 0..200 {
        check_tree(seed, 40);
    }
}

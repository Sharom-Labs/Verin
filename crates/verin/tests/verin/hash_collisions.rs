//! A content hash only says where to look. These hold for any hash; in a
//! build with the feature `short-hashes` (`just test-short-hashes`) each
//! family below has more members than there are hashes.

use std::cmp::Ordering;
use std::collections::HashSet;

use verin::*;

use crate::support::{integer, symbol, with_ctx};

const MEMBERS: i64 = 70;

fn square(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.power(e, integer(ctx, 2)?)
}

/// `(x + k)*(x - k)`, not expanded.
fn product(ctx: &Ctx<'_>, x: Expr, k: i64) -> Result<Expr, Error> {
    ctx.multiply(
        ctx.add(x, integer(ctx, k)?)?,
        ctx.add(x, integer(ctx, -k)?)?,
    )
}

fn distinct(ctx: &Ctx<'_>, family: &[Expr]) {
    let hashes: HashSet<u128> = family.iter().map(|&e| ctx.content_hash(e)).collect();
    assert_eq!(hashes.len() < family.len(), SHORT_HASHES);
    let handles: HashSet<Expr> = family.iter().copied().collect();
    assert_eq!(handles.len(), family.len());
    for (i, &a) in family.iter().enumerate() {
        for &b in &family[i + 1..] {
            assert_ne!(ctx.compare(a, b), Ordering::Equal);
            assert_eq!(ctx.compare(a, b), ctx.compare(b, a).reverse());
        }
    }
}

#[test]
#[ignore = "slow: every pair of several families"]
fn expressions_with_one_hash_stay_apart() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x")?;
        let mut families = vec![Vec::new(); 5];
        for k in 1..=MEMBERS {
            let n = integer(ctx, k)?;
            let product = product(ctx, x, k)?;
            families[0].push(n);
            families[1].push(symbol(ctx, &format!("x{k}"))?);
            families[2].push(ctx.add(x, n)?);
            families[3].push(product);
            families[4].push(ctx.fresh_symbol(k as u32, SymbolOptions::default())?);
        }
        for family in &families {
            distinct(ctx, family);
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: many operations"]
fn deferred_results_belong_to_their_own_call() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x")?;
        let deferred = (1..=MEMBERS)
            .map(|k| {
                ctx.lazy()
                    .expand(product(ctx, x, k)?, ExpandOptions::default())
            })
            .collect::<Result<Vec<_>, Error>>()?;
        // Forced last to first: no result may come from a neighbor.
        for (k, &e) in (1..=MEMBERS).rev().zip(deferred.iter().rev()) {
            let expected = ctx.add(square(ctx, x)?, integer(ctx, -k * k)?)?;
            assert_eq!(ctx.force(e)?, expected, "k = {k}");
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: many terms"]
fn sums_collect_equal_terms_and_no_others() {
    with_ctx(|ctx| {
        let symbols = (1..=MEMBERS)
            .map(|k| symbol(ctx, &format!("x{k}")))
            .collect::<Result<Vec<_>, Error>>()?;
        let (mut forward, mut backward) = (integer(ctx, 0)?, integer(ctx, 0)?);
        for _ in 0..2 {
            for (&a, &b) in symbols.iter().zip(symbols.iter().rev()) {
                forward = ctx.add(forward, a)?;
                backward = ctx.add(backward, b)?;
            }
        }
        assert_eq!(forward, backward);
        let NodeView::Call { arguments, .. } = ctx.view(forward)? else {
            panic!("not a sum");
        };
        assert_eq!(arguments.len(), symbols.len());
        Ok(())
    });
}

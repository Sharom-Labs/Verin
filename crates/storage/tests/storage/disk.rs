//! The on-disk store: damage is a miss, eviction keeps the cap, abandoned
//! temporary files go, and concurrent writers never produce a wrong answer.

use std::sync::Arc;
use std::time::Duration;

use verin_execution::FakeClock;
use verin_kernel::*;
use verin_storage::{CacheConfig, DiskCache, checksum};

use crate::support::*;

/// Stores `test.double(x)` and returns the entry's path.
fn stored_entry(
    cache: &Arc<DiskCache>,
    clock: &Arc<FakeClock>,
    directory: &std::path::Path,
) -> std::path::PathBuf {
    let workspace = workspace_with(registry(), cache);
    run(&workspace, clock, |ctx| {
        call(ctx, "test.double", symbol(ctx, "x"))
    });
    let files = entry_files(directory);
    assert_eq!(files.len(), 1);
    files[0].clone()
}

/// Puts the entry of `other` in the place of `path`, under the key that the
/// entry there has, as if the keys of the two calls were one.
fn collide(other: &std::path::Path, path: &std::path::Path) {
    // After the 16-byte header: the checksum of all that follows it, then
    // the key.
    let key = std::fs::read(path).unwrap()[32..48].to_vec();
    let mut bytes = std::fs::read(other).unwrap();
    bytes[32..48].copy_from_slice(&key);
    let sum = checksum(&bytes[32..]).to_le_bytes();
    bytes[16..32].copy_from_slice(&sum);
    std::fs::write(path, &bytes).unwrap();
}

/// In a new workspace: the result is right, and whether it was computed.
fn recomputed(cache: &Arc<DiskCache>, clock: &Arc<FakeClock>) -> bool {
    let workspace = workspace_with(registry(), cache);
    run(&workspace, clock, |ctx| {
        let x = symbol(ctx, "x");
        let (value, computed) = call(ctx, "test.double", x)?;
        assert_eq!(value, Value::Expr(ctx.add(x, x)?));
        Ok(computed == 1)
    })
}

#[test]
#[ignore = "slow: temporary directory"]
fn damaged_entries_are_misses_and_are_replaced() {
    let directory = TemporaryDirectory::new();
    let clock = FakeClock::new();
    let cache = cache(directory.path(), &clock);
    let path = stored_entry(&cache, &clock, directory.path());
    let good = std::fs::read(&path).unwrap();
    assert!(!recomputed(&cache, &clock));
    let mut damages: Vec<Vec<u8>> = Vec::new();
    for index in [0, 20, 40, good.len() / 2, good.len() - 1] {
        let mut flipped = good.clone();
        flipped[index] ^= 0x10;
        damages.push(flipped);
    }
    damages.push(good[..good.len() - 3].to_vec());
    damages.push(Vec::new());
    damages.push(b"not a cache entry at all".to_vec());
    for damaged in damages {
        std::fs::write(&path, &damaged).unwrap();
        assert!(recomputed(&cache, &clock));
        // Recomputing stored a sound entry again.
        assert_eq!(std::fs::read(&path).unwrap(), good);
        assert!(!recomputed(&cache, &clock));
    }
}

#[test]
#[ignore = "slow: temporary directory"]
fn an_entry_at_another_key_is_never_an_answer() {
    // With short hashes calls share files, and replace each other's entries.
    if SHORT_HASHES {
        return;
    }
    let directory = TemporaryDirectory::new();
    let clock = FakeClock::new();
    let cache = cache(directory.path(), &clock);
    let path = stored_entry(&cache, &clock, directory.path());
    let workspace = workspace_with(registry(), &cache);
    run(&workspace, &clock, |ctx| {
        call(ctx, "test.double", symbol(ctx, "y"))
    });
    let other = entry_files(directory.path())
        .into_iter()
        .find(|file| *file != path)
        .unwrap();
    // The entry for y, placed under x's key.
    std::fs::copy(&other, &path).unwrap();
    assert!(recomputed(&cache, &clock));
}

#[test]
#[ignore = "slow: temporary directory"]
fn an_entry_for_other_settings_is_never_an_answer() {
    if SHORT_HASHES {
        return;
    }
    let directory = TemporaryDirectory::new();
    let clock = FakeClock::new();
    let cache = cache(directory.path(), &clock);
    let path = stored_entry(&cache, &clock, directory.path());
    let workspace = workspace_with(registry(), &cache);
    run(&workspace, &clock, |ctx| {
        let precise = std::sync::Arc::new(Settings {
            precision_bits: 300,
            ..Settings::default()
        });
        ctx.with_settings(precise, |ctx| call(ctx, "test.double", symbol(ctx, "x")))
    });
    let other = entry_files(directory.path())
        .into_iter()
        .find(|file| *file != path)
        .unwrap();
    // The same call at 300 bits, under the key of the default precision.
    collide(&other, &path);
    assert!(recomputed(&cache, &clock));
}

#[test]
#[ignore = "slow: temporary directory"]
fn an_entry_for_another_call_defines_nothing() {
    if SHORT_HASHES {
        return;
    }
    let directory = TemporaryDirectory::new();
    let clock = FakeClock::new();
    let cache = cache(directory.path(), &clock);
    let path = stored_entry(&cache, &clock, directory.path());
    let workspace = workspace_with(registry(), &cache);
    run(&workspace, &clock, |ctx| {
        call(ctx, "test.double", member(ctx, "y", "Reals")?)
    });
    let other = entry_files(directory.path())
        .into_iter()
        .find(|file| *file != path)
        .unwrap();
    collide(&other, &path);
    let workspace = workspace_with(registry(), &cache);
    run(&workspace, &clock, |ctx| {
        let (x, before) = (symbol(ctx, "x"), ctx.workspace_symbols().len());
        let (value, computed) = call(ctx, "test.double", x)?;
        assert_eq!((value, computed), (Value::Expr(ctx.add(x, x)?), 1));
        assert_eq!(ctx.workspace_symbols().len(), before);
        // y is still free to be any symbol.
        ctx.symbol("y", SymbolOptions::default())?;
        Ok(())
    });
}

#[test]
#[ignore = "slow: temporary directory"]
fn eviction_keeps_the_cap_and_the_recently_used() {
    // With short hashes calls share files, and replace each other's entries.
    if SHORT_HASHES {
        return;
    }
    let directory = TemporaryDirectory::new();
    let clock = FakeClock::new();
    let size_limit = 3_000;
    let cache = DiskCache::new(CacheConfig {
        size_limit,
        ..config(directory.path(), &clock)
    });
    let workspace = workspace_with(registry(), &cache);
    run(&workspace, &clock, |ctx| {
        for index in 0..60 {
            clock.advance(Duration::from_secs(10));
            call(ctx, "test.quick", symbol(ctx, &format!("s{index}")))?;
            if index >= 1 {
                // s0 is used again after every write: always the newest.
                clock.advance(Duration::from_secs(10));
                assert_eq!(call(ctx, "test.quick", symbol(ctx, "s0"))?.1, 0);
            }
        }
        Ok(())
    });
    let report = cache.sweep().unwrap();
    let total: u64 = entry_files(directory.path())
        .iter()
        .map(|path| std::fs::metadata(path).unwrap().len())
        .sum();
    assert!(
        total <= size_limit,
        "{total} bytes kept, limit {size_limit}"
    );
    assert_eq!(report.bytes, total);
    assert!(report.entries < 60);
    run(&workspace, &clock, |ctx| {
        assert_eq!(call(ctx, "test.quick", symbol(ctx, "s0"))?.1, 0);
        assert_eq!(call(ctx, "test.quick", symbol(ctx, "s59"))?.1, 0);
        assert_eq!(call(ctx, "test.quick", symbol(ctx, "s1"))?.1, 1);
        Ok(())
    });
}

#[test]
#[ignore = "slow: temporary directory"]
fn sweeps_remove_abandoned_temporary_files() {
    let directory = TemporaryDirectory::new();
    let clock = FakeClock::new();
    let cache = cache(directory.path(), &clock);
    let path = stored_entry(&cache, &clock, directory.path());
    let set_time = |path: &std::path::Path, seconds: u64| {
        std::fs::File::options()
            .write(true)
            .open(path)
            .unwrap()
            .set_modified(std::time::UNIX_EPOCH + Duration::from_secs(seconds))
            .unwrap();
    };
    // Now is two hours after the epoch on the fake clock.
    clock.advance(Duration::from_secs(7200));
    let abandoned = path.with_extension("99-0.tmp");
    std::fs::write(&abandoned, b"half an entry").unwrap();
    set_time(&abandoned, 3000);
    let fresh = path.with_extension("98-0.tmp");
    std::fs::write(&fresh, b"being written").unwrap();
    set_time(&fresh, 7000);
    let report = cache.sweep().unwrap();
    assert_eq!(report.removed_temporary, 1);
    assert!(!abandoned.exists());
    assert!(fresh.exists());
    assert_eq!(report.entries, 1);
}

#[test]
#[ignore = "slow: temporary directory and threads"]
fn concurrent_writers_never_give_a_wrong_answer() {
    // With short hashes calls share files, and replace each other's entries.
    if SHORT_HASHES {
        return;
    }
    let directory = TemporaryDirectory::new();
    let clock = FakeClock::new();
    // Two caches on one folder stand in for two processes.
    let caches = [
        cache(directory.path(), &clock),
        cache(directory.path(), &clock),
    ];
    std::thread::scope(|scope| {
        for thread in 0..4 {
            let cache = caches[thread % 2].clone();
            let clock = clock.clone();
            scope.spawn(move || {
                for round in 0..3 {
                    let workspace = workspace_with(registry(), &cache);
                    run(&workspace, &clock, |ctx| {
                        for index in 0..20 {
                            let name = format!("v{}", (index * 7 + thread + round) % 20);
                            let x = symbol(ctx, &name);
                            let (value, _) = call(ctx, "test.double", x)?;
                            assert_eq!(value, Value::Expr(ctx.add(x, x)?));
                        }
                        Ok(())
                    });
                }
            });
        }
    });
    assert_eq!(entry_files(directory.path()).len(), 20);
    let statistics = caches[0].statistics();
    assert!(
        statistics.hits > 0,
        "{statistics:?} {:?}",
        caches[1].statistics()
    );
}

#[test]
#[ignore = "slow: temporary directory"]
fn entries_from_other_processes_are_found_after_the_listing_refreshes() {
    let directory = TemporaryDirectory::new();
    let clock = FakeClock::new();
    // Ours never writes (its minimum work is an hour); theirs always does.
    let ours = DiskCache::new(CacheConfig {
        minimum_work: Duration::from_secs(3600),
        ..config(directory.path(), &clock)
    });
    let theirs = cache(directory.path(), &clock);
    // Our first lookup lists the shard, without the entry.
    assert!(recomputed(&ours, &clock));
    assert!(recomputed(&theirs, &clock));
    // Our listing is young: their entry is not seen yet (a miss, never a
    // wrong answer).
    clock.advance(Duration::from_secs(5));
    assert!(recomputed(&ours, &clock));
    clock.advance(Duration::from_secs(6));
    assert!(!recomputed(&ours, &clock));
}

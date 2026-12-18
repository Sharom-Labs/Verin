//! The disk cache: status, turning it off, and an unusable folder.

use verin_execution::FakeClock;
use verin_kernel::*;
use verin_storage::{CacheConfig, CacheStatus, DiskCache};

use crate::support::*;

#[test]
#[ignore = "slow: temporary directory"]
fn status_reports_the_folder_and_counts() {
    let directory = TemporaryDirectory::new();
    let clock = FakeClock::new();
    let cache = cache(directory.path(), &clock);
    let registry = registry();
    let workspace = workspace_with(registry.clone(), &cache);
    run(&workspace, &clock, |ctx| {
        let x = symbol(ctx, "x");
        call(ctx, "test.double", x)?;
        call(ctx, "test.double", x)
    });
    let CacheStatus::Active {
        directory: folder,
        statistics,
        ..
    } = cache.status(&registry)
    else {
        panic!("expected an active cache: {}", cache.status(&registry));
    };
    assert!(folder.starts_with(directory.path()));
    assert_eq!(
        (statistics.hits, statistics.misses, statistics.writes),
        (1, 1, 1)
    );
}

#[test]
#[ignore = "slow: temporary directory"]
fn turned_off_every_call_computes() {
    let directory = TemporaryDirectory::new();
    let clock = FakeClock::new();
    let cache = cache(directory.path(), &clock);
    cache.set_enabled(false);
    let workspace = workspace_with(registry(), &cache);
    run(&workspace, &clock, |ctx| {
        let x = symbol(ctx, "x");
        assert_eq!(call(ctx, "test.double", x)?.1, 1);
        assert_eq!(call(ctx, "test.double", x)?.1, 1);
        Ok(())
    });
    assert!(matches!(cache.status(&registry()), CacheStatus::Off { .. }));
    assert!(entry_files(directory.path()).is_empty());
    cache.set_enabled(true);
    assert!(cache.status(&registry()).is_active());
}

#[test]
fn an_unusable_folder_means_running_uncached() {
    let _test = verin_test_support::start();
    let clock = FakeClock::new();
    // A folder below a file can never be created.
    let file = std::env::current_exe().unwrap();
    let cache = DiskCache::new(config(&file.join("cache"), &clock));
    let status = cache.status(&registry());
    let CacheStatus::Unavailable { reason } = &status else {
        panic!("expected an unavailable cache, got {status}");
    };
    assert!(reason.contains("cannot create"), "{reason}");
    let workspace = workspace_with(registry(), &cache);
    run(&workspace, &clock, |ctx| {
        let x = symbol(ctx, "x");
        let (value, computed) = call(ctx, "test.double", x)?;
        assert_eq!(value, Value::Expr(ctx.add(x, x)?));
        assert_eq!(computed, 1);
        Ok(())
    });
}

#[test]
fn a_build_without_a_source_stamp_has_no_cache() {
    let _test = verin_test_support::start();
    if verin_storage::SOURCE_STAMP.is_some() {
        return;
    }
    let clock = FakeClock::new();
    let file = std::env::current_exe().unwrap();
    let cache = DiskCache::new(CacheConfig {
        source_stamp: None,
        ..config(&file, &clock)
    });
    // The folder check fails first here; the identity is checked on its own.
    assert!(!cache.status(&registry()).is_active());
    assert!(verin_storage::BuildIdentity::current(&registry()).is_err());
}

#[test]
fn a_second_attach_is_refused() {
    let _test = verin_test_support::start();
    let clock = FakeClock::new();
    let cache = cache(std::path::Path::new("unused"), &clock);
    let workspace = Workspace::new(registry());
    assert!(cache.attach(&workspace));
    assert!(!cache.attach(&workspace));
}

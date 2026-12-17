//! The build identity: deterministic for the same sources and registry,
//! and another build never reads this one's entries.

use cedar_execution::FakeClock;
use cedar_storage::{BuildIdentity, CacheConfig, DiskCache};

use crate::support::*;

#[test]
fn identities_follow_the_source_stamp_and_the_registry() {
    let _test = cedar_test_support::start();
    let identity = BuildIdentity::new("stamp", &registry());
    assert_eq!(identity, BuildIdentity::new("stamp", &registry()));
    assert_ne!(identity, BuildIdentity::new("other stamp", &registry()));
    assert_ne!(identity, BuildIdentity::new("stamp", &extended_registry()));
    assert_ne!(identity.key(1), identity.key(2));
    assert_ne!(
        identity.key(1),
        BuildIdentity::new("other stamp", &registry()).key(1)
    );
}

#[test]
#[ignore = "slow: temporary directory"]
fn another_build_misses() {
    let directory = TemporaryDirectory::new();
    let clock = FakeClock::new();
    let ours = cache(directory.path(), &clock);
    let theirs = DiskCache::new(CacheConfig {
        source_stamp: Some("edited build".into()),
        ..config(directory.path(), &clock)
    });
    let count = |cache: &std::sync::Arc<DiskCache>, registry| {
        let workspace = workspace_with(registry, cache);
        run(&workspace, &clock, |ctx| {
            Ok(call(ctx, "test.double", symbol(ctx, "x"))?.1)
        })
    };
    assert_eq!(count(&ours, registry()), 1);
    assert_eq!(count(&ours, registry()), 0);
    assert_eq!(count(&theirs, registry()), 1);
    assert_eq!(count(&ours, extended_registry()), 1);
    assert_eq!(count(&ours, registry()), 0);
    assert_eq!(entry_files(directory.path()).len(), 3);
}

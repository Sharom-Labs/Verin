//! The result-cache hook: which calls consult it, and the cache key.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use verin_execution::Run;
use verin_kernel::*;

use crate::support::*;

/// Answers every call by computing it, counting what it saw.
#[derive(Default)]
struct Counting {
    calls: AtomicUsize,
    keys: Mutex<Vec<u128>>,
}

impl ResultCache for Counting {
    fn as_any(&self) -> &dyn std::any::Any {
        self
    }

    fn call(
        &self,
        ctx: &Ctx<'_>,
        operation: OperationId,
        arguments: &[Value],
        compute: Compute<'_>,
    ) -> Result<Value, Error> {
        self.calls.fetch_add(1, Ordering::SeqCst);
        self.keys
            .lock()
            .unwrap()
            .push(ctx.cache_key(operation, arguments)?);
        compute(ctx)
    }
}

fn cached_registry() -> Arc<Registry> {
    let mut b = builder();
    b.cacheable("test.double");
    Arc::new(b.finish(DECLARED).unwrap())
}

fn with_cache<R>(cache: Arc<Counting>, body: impl FnOnce(&Ctx<'_>) -> R) -> R {
    let ws = Workspace::new(cached_registry());
    assert!(ws.attach_result_cache(cache.clone()).is_ok());
    assert!(ws.attach_result_cache(cache).is_err());
    ws.run(Arc::new(Settings::default()), &Run::unlimited(), body)
}

#[test]
fn only_cacheable_operations_consult_the_cache() {
    let _test = verin_test_support::start();
    let cache = Arc::new(Counting::default());
    with_cache(cache.clone(), |ctx| {
        let x = sym(ctx, "x");
        let doubled = ctx.call_named("test.double", &[Value::Expr(x)]).unwrap();
        assert_eq!(doubled, Value::Expr(ctx.add(x, x).unwrap()));
        let registry = ctx.registry();
        assert!(registry.is_cacheable(registry.operation("test.double").unwrap()));
        assert!(!registry.is_cacheable(registry.operation("test.spin").unwrap()));
    });
    assert_eq!(cache.calls.load(Ordering::SeqCst), 1);
}

#[test]
fn calls_inside_assumed_scopes_bypass_the_cache() {
    let _test = verin_test_support::start();
    let cache = Arc::new(Counting::default());
    with_cache(cache.clone(), |ctx| {
        let x = sym(ctx, "x");
        ctx.with_assumed_facts(&[(x, Facts::default())], |ctx| {
            ctx.call_named("test.double", &[Value::Expr(x)]).unwrap();
        });
    });
    assert_eq!(cache.calls.load(Ordering::SeqCst), 0);
}

#[test]
#[cfg_attr(feature = "short-hashes", ignore = "six-bit hashes")]
fn cache_keys_follow_structure_and_result_settings_only() {
    let _test = verin_test_support::start();
    let key = |settings: Settings, name: &str| {
        let ws = Workspace::new(cached_registry());
        ws.run(Arc::new(settings), &Run::unlimited(), |ctx| {
            let operation = ctx.operation("test.double").unwrap();
            ctx.cache_key(operation, &[Value::Expr(sym(ctx, name))])
                .unwrap()
        })
    };
    let plain = key(Settings::default(), "x");
    assert_eq!(plain, key(Settings::default(), "x"));
    assert_ne!(plain, key(Settings::default(), "y"));
    let limited = Settings {
        threads: 4,
        recording: true,
        ..Settings::default()
    };
    assert_eq!(plain, key(limited, "x"));
    let precise = Settings {
        precision_bits: 200,
        ..Settings::default()
    };
    assert_ne!(plain, key(precise, "x"));
}

#[test]
fn unknown_cacheable_operations_fail_registration() {
    let mut b = builder();
    b.cacheable("test.absent");
    assert!(matches!(
        b.finish(DECLARED),
        Err(RegistrationError::UnknownOperation(name)) if name == "test.absent"
    ));
}

#[test]
fn fingerprints_follow_declarations_not_registration_order() {
    let _test = verin_test_support::start();
    let plain = registry().fingerprint();
    assert_eq!(plain, registry().fingerprint());
    assert_ne!(plain, cached_registry().fingerprint());
    let mut extended = builder();
    extended
        .operation("test.extra", |_, _| Ok(Value::Nothing))
        .unwrap();
    let extended = extended.finish(&declared_with(&["test.extra"])).unwrap();
    assert_ne!(plain, extended.fingerprint());
}

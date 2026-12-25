//! Save files: round trips, symbols by name, conflicts, pending values,
//! damaged files, and the cache entries they carry.

use std::sync::Arc;

use verin_execution::{FakeClock, Run};
use verin_kernel::*;
use verin_storage::{
    SaveOptions, Saved, SavedItem, SavedWork, WORK_TAG, WORK_VERSION, WallClock, load, save,
};

use crate::support::*;

fn options(clock: &Arc<FakeClock>) -> SaveOptions {
    SaveOptions {
        clock: WallClock::Fake(clock.clone()),
        ..SaveOptions::default()
    }
}

fn value(e: Expr) -> SavedItem {
    SavedItem::Value(Value::Expr(e))
}

/// Items exercising every item kind.
fn sample(ctx: &Ctx<'_>) -> Result<Vec<(String, SavedItem)>, Error> {
    let t = member(ctx, "t", "Reals")?;
    let x = symbol(ctx, "x");
    let sum = ctx.add(t, ctx.multiply(x, ctx.integer(Integer::from_i64(3))?)?)?;
    let inverse = ctx.power(x, ctx.integer(Integer::from_i64(-1))?)?;
    let guarded = ctx.multiply(x, inverse)?;
    Ok(vec![
        ("F".into(), value(sum)),
        ("one".into(), value(guarded)),
        (
            "pair".into(),
            SavedItem::Tuple(vec![
                value(t),
                SavedItem::Value(Value::Integer(Integer::from_i64(7))),
            ]),
        ),
        (
            "substitution".into(),
            SavedItem::Mapping(vec![(value(x), value(ctx.integer(Integer::from_i64(2))?))]),
        ),
        (
            "notes".into(),
            SavedItem::List(vec![
                SavedItem::Value(Value::Text("label".into())),
                SavedItem::Value(Value::Bool(true)),
                SavedItem::Value(Value::Nothing),
            ]),
        ),
    ])
}

fn in_workspace<R>(body: impl FnOnce(&Ctx<'_>) -> Result<R, Error>) -> R {
    let test = verin_test_support::start();
    let workspace = Workspace::new(registry());
    test.track_engine_memory(workspace.engine_memory());
    let result = workspace
        .run(Arc::new(Settings::default()), &Run::unlimited(), body)
        .unwrap();
    drop(workspace);
    test.finish();
    result
}

fn saved_sample(clock: &Arc<FakeClock>) -> Saved {
    in_workspace(|ctx| save(ctx, &sample(ctx)?, &options(clock)))
}

#[test]
fn values_round_trip_into_a_fresh_workspace() {
    let clock = FakeClock::new();
    clock.advance(std::time::Duration::from_secs(1_800_000_000));
    let saved = saved_sample(&clock);
    assert_eq!(saved.bytes[8..12], WORK_TAG);
    assert_eq!(saved.bytes[12..16], WORK_VERSION.to_le_bytes());
    assert_eq!(saved.cache_entries, 0);
    in_workspace(|ctx| {
        let work: SavedWork = load(ctx, &saved.bytes)?;
        assert_eq!(
            work.names().collect::<Vec<_>>(),
            ["F", "one", "pair", "substitution", "notes"]
        );
        assert_eq!(work.saved_at, 1_800_000_000);
        assert_eq!(work.engine_version, verin_storage::ENGINE_VERSION);
        assert_eq!(work.items(), sample(ctx)?.as_slice());
        assert!(work.get("missing").is_none());
        // Saving what was loaded gives the same bytes.
        assert_eq!(
            save(ctx, work.items(), &options(&clock))?.bytes,
            saved.bytes
        );
        Ok(())
    });
}

#[test]
fn unreferenced_symbols_are_restored_in_each_workspace() {
    let clock = FakeClock::new();
    let make = |reverse| {
        in_workspace(|ctx| {
            if reverse {
                symbol(ctx, "z");
            }
            member(ctx, "unused", "Reals")?;
            if !reverse {
                symbol(ctx, "z");
            }
            save(ctx, &[], &options(&clock))
        })
    };
    let saved = make(true);
    assert_eq!(saved.bytes, make(false).bytes);
    in_workspace(|ctx| {
        let work = load(ctx, &saved.bytes)?;
        assert_eq!(work.names().count(), 0);
        let restored = ctx
            .existing_symbol("unused", &Decorations::default())
            .unwrap();
        assert_eq!(restored, member(ctx, "unused", "Reals")?);
        assert!(ctx.existing_symbol("z", &Decorations::default()).is_some());
        Ok(())
    });
}

#[test]
fn a_conflicting_symbol_raises_name_conflict() {
    let clock = FakeClock::new();
    let saved = saved_sample(&clock);
    in_workspace(|ctx| {
        // `t` is a real number in the file and a complex one here.
        symbol(ctx, "t");
        let error = load(ctx, &saved.bytes).unwrap_err();
        assert!(
            matches!(&error.kind, ErrorKind::NameConflict { name } if name == "t"),
            "{error:?}"
        );
        Ok(())
    });
}

#[test]
fn loading_into_a_workspace_with_the_same_symbols_shares_them() {
    let clock = FakeClock::new();
    let saved = saved_sample(&clock);
    in_workspace(|ctx| {
        let t = member(ctx, "t", "Reals")?;
        let work = load(ctx, &saved.bytes)?;
        let Some(SavedItem::Tuple(pair)) = work.get("pair") else {
            panic!("expected a tuple");
        };
        assert_eq!(pair[0], value(t));
        Ok(())
    });
}

#[test]
fn names_must_be_distinct() {
    let clock = FakeClock::new();
    in_workspace(|ctx| {
        let x = value(symbol(ctx, "x"));
        let error = save(
            ctx,
            &[("a".into(), x.clone()), ("a".into(), x)],
            &options(&clock),
        )
        .unwrap_err();
        assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
        Ok(())
    });
}

#[test]
fn pending_values_are_computed_before_saving() {
    let clock = FakeClock::new();
    in_workspace(|ctx| {
        let x = symbol(ctx, "x");
        let pending = ctx.pending(PendingSpec {
            operation: ctx.operation("test.quick").unwrap(),
            arguments: vec![Value::Expr(x)],
            settings: ctx.settings().clone(),
            facts: Facts::default(),
        })?;
        let inside = ctx.add(pending, ctx.integer(Integer::from_i64(1))?)?;
        let saved = save(ctx, &[("e".into(), value(inside))], &options(&clock))?;
        let work = load(ctx, &saved.bytes)?;
        let expected = ctx.add(x, ctx.integer(Integer::from_i64(1))?)?;
        assert_eq!(work.get("e"), Some(&value(expected)));
        Ok(())
    });
}

#[test]
fn damaged_save_files_raise_and_never_load_partly() {
    let clock = FakeClock::new();
    let saved = saved_sample(&clock);
    in_workspace(|ctx| {
        let truncated = &saved.bytes[..saved.bytes.len() - 1];
        assert!(matches!(
            load(ctx, truncated).unwrap_err().kind,
            ErrorKind::InvalidArgument { .. }
        ));
        let mut other_version = saved.bytes.clone();
        other_version[12] = 99;
        let error = load(ctx, &other_version).unwrap_err();
        assert!(error.message.contains("version 99"), "{}", error.message);
        let mut extra = saved.bytes.clone();
        extra.push(0);
        assert!(load(ctx, &extra).is_err());
        Ok(())
    });
}

#[test]
#[ignore = "slow: temporary directory"]
fn cache_entries_travel_without_seeding_the_destination_cache() {
    let source = TemporaryDirectory::new();
    let destination = TemporaryDirectory::new();
    let clock = FakeClock::new();
    let source_cache = cache(source.path(), &clock);
    let workspace = workspace_with(registry(), &source_cache);
    let (with_cache, without_cache) = run(&workspace, &clock, |ctx| {
        let x = symbol(ctx, "x");
        let (doubled, _) = call(ctx, "test.double", x)?;
        let items = [("doubled".to_string(), SavedItem::Value(doubled))];
        let with_cache = save(ctx, &items, &options(&clock))?;
        let without_cache = save(
            ctx,
            &items,
            &SaveOptions {
                include_cache: false,
                ..options(&clock)
            },
        )?;
        let capped = save(
            ctx,
            &items,
            &SaveOptions {
                cache_size_limit: 10,
                ..options(&clock)
            },
        )?;
        assert_eq!(
            (capped.cache_entries, capped.cache_entries_left_out),
            (0, 1)
        );
        Ok((with_cache, without_cache))
    });
    assert_eq!(with_cache.cache_entries, 1);
    assert_eq!(without_cache.cache_entries, 0);

    // Another machine: an empty cache, the same build.
    let destination_cache = cache(destination.path(), &clock);
    let workspace = workspace_with(registry(), &destination_cache);
    run(&workspace, &clock, |ctx| {
        let work = load(ctx, &with_cache.bytes)?;
        assert_eq!((work.cache_entries, work.cache_entries_imported), (1, 0));
        let x = symbol(ctx, "x");
        assert_eq!(
            work.get("doubled"),
            Some(&SavedItem::Value(Value::Expr(ctx.add(x, x)?)))
        );
        // The first value must come from actual computation, not the save
        // file. The trusted local cache still answers the next call.
        assert_eq!(call(ctx, "test.double", x)?.1, 1);
        assert_eq!(call(ctx, "test.double", x)?.1, 0);
        Ok(())
    });

    // Another build ignores the entries; the values still load.
    let other = TemporaryDirectory::new();
    let other_cache = cache(other.path(), &clock);
    let workspace = workspace_with(extended_registry(), &other_cache);
    run(&workspace, &clock, |ctx| {
        let work = load(ctx, &with_cache.bytes)?;
        assert_eq!((work.cache_entries, work.cache_entries_imported), (1, 0));
        let x = symbol(ctx, "x");
        assert_eq!(
            work.get("doubled"),
            Some(&SavedItem::Value(Value::Expr(ctx.add(x, x)?)))
        );
        assert_eq!(call(ctx, "test.double", x)?.1, 1);
        Ok(())
    });
}

#[test]
fn saved_values_cannot_hide_unbounded_lists_inside_one_item() {
    in_workspace(|ctx| {
        // No expression nodes, one item named x. Its Value is nested
        // singleton lists around True, followed by the empty cache.
        let mut bytes = verin_format::header(WORK_TAG, WORK_VERSION);
        bytes.extend_from_slice(&[0, 0, 0, 0, 1, 1, b'x', 0]);
        for _ in 0..1000 {
            bytes.extend_from_slice(&[5, 1]);
        }
        bytes.extend_from_slice(&[1, 1, 0]);
        let error = load(ctx, &bytes).unwrap_err();
        assert!(error.message.contains("nesting"), "{error}");
        Ok(())
    });
}

#[test]
fn saving_rejects_a_container_too_deep_to_reload() {
    in_workspace(|ctx| {
        let mut item = SavedItem::Value(Value::Nothing);
        for _ in 0..257 {
            item = SavedItem::Tuple(vec![item]);
        }
        let error = save(ctx, &[("tree".into(), item)], &options(&FakeClock::new())).unwrap_err();
        assert!(error.message.contains("nest too deeply"), "{error}");
        Ok(())
    });
}

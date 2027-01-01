use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use verin_arithmetic::Integer;
use verin_execution::{CancelToken, Clock, EngineMemory, FakeClock, Limits, Run};
use verin_kernel::*;

use crate::support::*;

#[test]
fn facts_of_a_pending_value_never_force_it() {
    with_ctx(|ctx| {
        let x = sym(ctx, "x");
        let facts = Facts {
            bits: FactBits(FactBits::POSITIVE),
            ..Facts::default()
        };
        let spec = PendingSpec {
            operation: ctx.operation("test.double").unwrap(),
            arguments: vec![Value::Expr(x)],
            settings: Arc::clone(ctx.settings()),
            facts,
        };
        let p = ctx.pending(spec)?;
        assert!(matches!(ctx.view(p)?, NodeView::Pending(_)));
        assert!(ctx.facts(p)?.bits.contains(FactBits::POSITIVE));
        assert!(matches!(ctx.view(p)?, NodeView::Pending(_)));
        assert_eq!(ctx.force(p)?, ctx.add(x, x)?);
        Ok(())
    });
}

static COUNTED_CALLS: AtomicUsize = AtomicUsize::new(0);

/// Doubles its argument and counts how often it ran.
fn counted_double(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    COUNTED_CALLS.fetch_add(1, Ordering::SeqCst);
    let [Value::Expr(e)] = args else {
        unreachable!()
    };
    Ok(Value::Expr(ctx.add(*e, *e)?))
}

/// Gives the work back instead of doing it.
fn itself(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let operation = ctx.operation("test.itself").unwrap();
    Ok(Value::Expr(ctx.defer_operation(operation, args.to_vec())?))
}

/// Returns the working precision in effect as an integer.
fn precision(ctx: &Ctx<'_>, _args: &[Value]) -> Result<Value, Error> {
    let bits = i64::from(ctx.settings().precision_bits);
    Ok(Value::Expr(ctx.integer(Integer::from_i64(bits))?))
}

fn extended() -> Arc<Registry> {
    let mut b = builder();
    b.operation("test.counted_double", counted_double).unwrap();
    b.operation("test.itself", itself).unwrap();
    b.operation("test.precision", precision).unwrap();
    Arc::new(
        b.finish(&declared_with(&[
            "test.counted_double",
            "test.itself",
            "test.precision",
        ]))
        .unwrap(),
    )
}

fn spec(ctx: &Ctx<'_>, operation: &str, arguments: Vec<Value>) -> PendingSpec {
    PendingSpec {
        operation: ctx.operation(operation).unwrap(),
        arguments,
        settings: Arc::clone(ctx.settings()),
        facts: Facts::default(),
    }
}

#[test]
fn forcing_twice_computes_once() {
    with_registry(extended(), |ctx| {
        let x = sym(ctx, "x");
        let p = ctx.pending(spec(ctx, "test.counted_double", vec![Value::Expr(x)]))?;
        // The same specification is the same value.
        let q = ctx.pending(spec(ctx, "test.counted_double", vec![Value::Expr(x)]))?;
        assert_eq!(p, q);
        assert_eq!(ctx.force(p)?, ctx.add(x, x)?);
        assert_eq!(ctx.force(q)?, ctx.add(x, x)?);
        assert_eq!(COUNTED_CALLS.load(Ordering::SeqCst), 1);
        Ok(())
    });
}

#[test]
fn calls_with_one_content_key_stay_different_values() {
    with_ctx(|ctx| {
        // With six-bit hashes two of the numbers share one; otherwise any do.
        let numbers: Vec<Expr> = (0..65).map(|n| int(ctx, n)).collect();
        let hash = |e: Expr| ctx.content_hash(e);
        let pair = numbers.iter().enumerate().find_map(|(i, &a)| {
            let b = numbers[i + 1..].iter().find(|&&b| hash(a) == hash(b))?;
            Some((a, *b))
        });
        assert_eq!(pair.is_some(), SHORT_HASHES);
        let (a, b) = pair.unwrap_or((numbers[1], numbers[2]));
        let double = |e| ctx.pending(spec(ctx, "test.double", vec![Value::Expr(e)]));
        let (p, q) = (double(a)?, double(b)?);
        assert_ne!(p, q);
        assert_ne!(ctx.compare(p, q), std::cmp::Ordering::Equal);
        assert_eq!((double(a)?, double(b)?), (p, q));
        assert_eq!(ctx.force(p)?, ctx.add(a, a)?);
        assert_eq!(ctx.force(q)?, ctx.add(b, b)?);
        Ok(())
    });
}

#[test]
fn a_deferred_operation_that_returns_itself_is_an_internal_error() {
    with_registry(extended(), |ctx| {
        let x = Value::Expr(sym(ctx, "x"));
        let p = ctx.defer_operation(ctx.operation("test.itself").unwrap(), vec![x])?;
        for _ in 0..2 {
            let error = ctx.force(p).unwrap_err();
            assert!(matches!(error.kind, ErrorKind::Internal));
        }
        Ok(())
    });
}

#[test]
fn a_pending_value_keeps_the_settings_it_captured() {
    with_registry(extended(), |ctx| {
        let captured = Arc::new(Settings {
            precision_bits: 200,
            ..Settings::default()
        });
        let p = ctx.with_settings(captured, |inner| {
            inner.pending(spec(inner, "test.precision", vec![]))
        })?;
        let later = Arc::new(Settings {
            precision_bits: 10,
            ..Settings::default()
        });
        let result = ctx.with_settings(later, |inner| inner.force(p))?;
        assert_eq!(result, int(ctx, 200));
        Ok(())
    });
}

#[test]
fn a_deferred_call_can_be_traced_after_it_has_been_observed() {
    #[derive(Default)]
    struct Trace(std::sync::Mutex<Vec<Step>>);
    impl Recorder for Trace {
        fn record(&self, value: Step) {
            self.0.lock().unwrap().push(value);
        }
    }
    with_registry(extended(), |ctx| {
        let saved = Arc::new(Settings {
            precision_bits: 200,
            ..Settings::default()
        });
        let pending = ctx.with_settings(saved, |ctx| {
            ctx.pending(spec(ctx, "test.precision", vec![]))
        })?;
        assert_eq!(ctx.force(pending)?, int(ctx, 200));
        let observer = Arc::new(Settings {
            recording: true,
            precision_bits: 10,
            ..Settings::default()
        });
        let trace = Arc::new(Trace::default());
        let output = ctx.with_settings(observer, |ctx| {
            ctx.with_recorder(trace.clone(), |ctx| ctx.force_recorded(pending))
        })?;
        assert_eq!(output, int(ctx, 200));
        let steps = trace.0.lock().unwrap();
        assert!(steps.iter().any(|step| step.output == Value::Expr(output)));
        Ok(())
    });
}

#[test]
fn an_interrupted_force_names_the_value_to_resume() {
    let ws = workspace();
    let limits = Limits {
        time_limit: Some(Duration::from_secs(5)),
        ..Limits::default()
    };
    let clock = Clock::Fake(FakeClock::new());
    let run = Run::new(limits, clock, CancelToken::new(), EngineMemory::new(), 1);
    ws.run(Arc::new(Settings::default()), &run, |ctx| {
        let p = ctx.pending(spec(ctx, "test.spin", vec![])).unwrap();
        let NodeView::Pending(id) = ctx.view(p).unwrap() else {
            panic!("expected a pending value")
        };
        let error = ctx.force(p).unwrap_err();
        assert!(matches!(
            error.kind,
            ErrorKind::Interrupted { resume: Some(resume), .. } if resume == id
        ));
    });
}

#[test]
fn pending_values_mark_what_contains_them() {
    with_ctx(|ctx| {
        let x = sym(ctx, "x");
        let p = ctx.pending(spec(ctx, "test.double", vec![Value::Expr(x)]))?;
        let sum = ctx.add(p, x)?;
        assert!(ctx.facts(sum)?.bits.contains(FactBits::HAS_PENDING));
        assert!(!ctx.facts(x)?.bits.contains(FactBits::HAS_PENDING));
        Ok(())
    });
}

#[test]
fn one_pending_call_and_symbol_fit_a_small_incremental_budget() {
    let ws = workspace();
    let run = Run::unlimited();
    ws.run(Arc::new(Settings::default()), &run, |ctx| {
        // Warm the expression store, then charge only the first symbol and
        // deferred call. A small computation should not reserve two pages
        // of unused definitions and argument lists.
        let _ = int(ctx, 1);
        let before = ws.engine_memory().current();
        let x = sym(ctx, "x");
        let p = ctx.pending(spec(ctx, "test.double", vec![Value::Expr(x)]))?;
        let extra = ws.engine_memory().current() - before;
        assert!(
            extra <= 2048,
            "first symbol and pending call added {extra} bytes"
        );
        assert_eq!(ctx.force(p)?, ctx.add(x, x)?);
        Ok::<_, Error>(())
    })
    .unwrap();
}

#[test]
#[ignore = "slow: cross several arena growth boundaries"]
fn pending_calls_keep_their_operands_across_growth() {
    with_ctx(|ctx| {
        let mut pairs = Vec::new();
        for i in 0..256 {
            let x = sym(ctx, &format!("x{i}"));
            pairs.push((
                x,
                ctx.pending(spec(ctx, "test.double", vec![Value::Expr(x)]))?,
            ));
        }
        for (x, p) in pairs.into_iter().rev() {
            assert_eq!(ctx.force(p)?, ctx.add(x, x)?);
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: exercises the full expression depth budget"]
fn a_chain_of_deferred_operands_is_bounded_before_forcing() {
    with_ctx(|ctx| {
        let result = (0..=usize::from(verin_kernel::MAX_EXPRESSION_DEPTH))
            .try_fold(sym(ctx, "x"), |e, _| {
                ctx.pending(spec(ctx, "test.double", vec![Value::Expr(e)]))
            });
        let error = result.unwrap_err();
        assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
        assert!(error.message.contains("nesting"));
        Ok(())
    });
}

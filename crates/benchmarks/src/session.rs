//! One run of one workload: a fresh workspace, the program's setup, and the
//! single measured region it marks with [`Session::measure`].

use std::cell::Cell;
use std::hint::black_box;
use std::sync::{Arc, OnceLock};
use std::time::Instant;

use cedar::{CancelToken, Clock, Ctx, EngineMemory, Error, Limits, Run, Settings, Workspace};
use cedar_benchmark_harness::measurement::Sample;
use cedar_test_counters::process_counters;

/// The measuring side of a workload program.
pub struct Session<'a, 'w> {
    ctx: &'a Ctx<'w>,
    memory: &'a EngineMemory,
    sample: Cell<Option<Sample>>,
}

impl<'a, 'w> Session<'a, 'w> {
    pub fn ctx(&self) -> &'a Ctx<'w> {
        self.ctx
    }

    /// Runs `body` once and measures it: the CAS work of the workload.
    /// Everything before is setup, everything after is checking; neither
    /// is counted. A program measures exactly one region.
    pub fn measure<R>(&self, body: impl FnOnce() -> R) -> R {
        assert!(
            self.sample.get().is_none(),
            "a benchmark program measures exactly one region"
        );
        let bytes_before = self.memory.current();
        let before = process_counters();
        let started = Instant::now();
        let result = black_box(body());
        let wall = started.elapsed();
        let after = process_counters();
        let difference = |before: Option<u64>, after: Option<u64>| match (before, after) {
            (Some(before), Some(after)) => Some(after.saturating_sub(before)),
            _ => None,
        };
        self.sample.set(Some(Sample {
            instructions: difference(before.instructions, after.instructions),
            cycles: difference(before.cycles, after.cycles),
            cpu_nanoseconds: difference(before.cpu_ticks, after.cpu_ticks)
                .and_then(cpu_nanoseconds),
            wall_nanoseconds: u64::try_from(wall.as_nanos()).unwrap_or(u64::MAX),
            engine_peak_bytes: self.memory.peak().saturating_sub(bytes_before),
        }));
        result
    }
}

/// Darwin's `proc_pid_rusage` CPU times are absolute ticks (24 MHz on Apple
/// Silicon), not nanoseconds. Read the timebase once, outside the measured
/// interval, without adding another OS FFI call to the audited counter crate.
fn cpu_nanoseconds(ticks: u64) -> Option<u64> {
    static FREQUENCY: OnceLock<Option<u64>> = OnceLock::new();
    let frequency = (*FREQUENCY.get_or_init(|| {
        let output = std::process::Command::new("/usr/sbin/sysctl")
            .args(["-n", "hw.tbfrequency"])
            .output()
            .ok()?;
        if !output.status.success() {
            return None;
        }
        std::str::from_utf8(&output.stdout)
            .ok()?
            .trim()
            .parse::<u64>()
            .ok()
            .filter(|&hz| hz > 0)
    }))?;
    u64::try_from(u128::from(ticks) * 1_000_000_000 / u128::from(frequency)).ok()
}

/// A workload program: sets up, measures one region with
/// [`Session::measure`], and returns its result as text for checking.
pub type Program = fn(&Session<'_, '_>) -> Result<String, Error>;

/// The outcome of running a program once.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Execution {
    pub sample: Sample,
    pub result: String,
}

/// Runs `program` once in a fresh workspace on the process registry, so
/// nothing interned by an earlier run makes this one cheaper. No result
/// cache is attached: benchmarks always run uncached.
pub fn execute(program: Program) -> Result<Execution, String> {
    execute_with_threads(program, Settings::default().threads)
}

pub fn execute_with_threads(program: Program, threads: usize) -> Result<Execution, String> {
    let workspace = Workspace::new(cedar::registry());
    let memory = workspace.engine_memory().clone();
    let run = Run::new(
        Limits::default(),
        Clock::system(),
        CancelToken::new(),
        memory.clone(),
        threads,
    );
    let settings = Settings {
        threads,
        ..Settings::default()
    };
    let outcome = workspace.run(Arc::new(settings), &run, |ctx| {
        let session = Session {
            ctx,
            memory: &memory,
            sample: Cell::new(None),
        };
        let result = program(&session)?;
        Ok::<_, Error>((session.sample.get(), result))
    });
    match outcome {
        Ok((Some(sample), result)) => Ok(Execution { sample, result }),
        Ok((None, _)) => Err("the program measured no region".to_string()),
        Err(error) => Err(format!("{error:?}")),
    }
}

/// The empty program: measures a region that does nothing. Its cost is
/// what reading the counters adds to every region (the measurement floor).
pub fn empty(session: &Session<'_, '_>) -> Result<String, Error> {
    session.measure(|| ());
    Ok(String::new())
}

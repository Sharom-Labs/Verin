//! Running test binaries: listing, and running chunks of tests in worker
//! processes with one test thread each, calibrating before and after.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Arc;
use std::sync::Mutex;
use std::sync::atomic::AtomicBool;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc;
use std::time::{Duration, Instant};

use crate::calibration;
use crate::cargo::TestBinary;
use crate::libtest::{Outcome, Progress, ProgressParser, failure_output, parse_list};
use crate::measurement::GuardRecord;

/// The variable `verin-test-support` reads (kept in sync with
/// `verin_test_support::MEASUREMENTS_VARIABLE`).
pub const MEASUREMENTS_VARIABLE: &str = "VERIN_TEST_MEASUREMENTS";

/// Tests of one binary to run in one process.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Job {
    pub binary: usize,
    pub names: Vec<String>,
    /// Run ignored tests (`--ignored`).
    pub ignored: bool,
    /// Run without name filters: `names` are every test the harness runs by
    /// default (the regular tier). Each test then runs after the same tests
    /// every time, so one-time process costs (a test support's lazily built
    /// registry, first heap growth) always land on the same test, the first
    /// to need them, and no command-line limit applies.
    pub whole_binary: bool,
    /// A test of the same binary and tier, sorting before `names`, run first
    /// and not reported, so one-time process costs mostly land on it rather
    /// than on the first of `names` (ignored with `whole_binary`).
    pub warm_up: Option<String>,
}

/// One test's run inside a job.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TestRun {
    pub name: String,
    pub outcome: Outcome,
    /// Wall time seen from outside (harness progress output).
    pub progress_wall_nanoseconds: Option<u64>,
    /// The test's guard measurements, summed if it used several guards.
    pub record: Option<GuardRecord>,
    pub failure_output: Option<String>,
}

/// What a job produced.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JobResult {
    /// Jobs are numbered as they start; tests in one job are neighbors.
    pub group: usize,
    pub binary: usize,
    pub runs: Vec<TestRun>,
    /// Calibration times before and after the job.
    pub calibration_nanoseconds: [u64; 2],
    /// Tests that never ran because the process died first.
    pub unfinished: Vec<String>,
    /// The warm-up for rerunning `unfinished`: the last test that finished
    /// in this process (none if the process died before any finished).
    pub retry_warm_up: Option<String>,
    /// Growth of the process's live heap from its first to last measured test.
    pub process_growth_bytes: Option<i64>,
}

/// Where and how jobs run.
#[derive(Clone, Debug)]
pub struct RunContext {
    pub measurements_directory: PathBuf,
    /// Extra directories for the dynamic library search path.
    pub library_directories: Vec<PathBuf>,
    pub workers: usize,
    pub calibration_runs: usize,
    /// A test running longer than this is killed and reported as crashed.
    pub timeout: Duration,
}

/// Lists a binary's tests: all of them, and the ignored ones.
pub fn list_tests(binary: &TestBinary) -> Result<(Vec<String>, Vec<String>), String> {
    let list = |ignored: bool| -> Result<Vec<String>, String> {
        let mut command = Command::new(&binary.executable);
        command
            .args(["--list", "--format", "terse"])
            .current_dir(&binary.directory);
        if ignored {
            command.arg("--ignored");
        }
        let output = command
            .output()
            .map_err(|error| format!("cannot list {}: {error}", binary.executable.display()))?;
        Ok(parse_list(&String::from_utf8_lossy(&output.stdout)))
    };
    Ok((list(false)?, list(true)?))
}

/// The ignore reasons of `names`, asked from the harness without running
/// anything (it prints `ignored, reason` for each).
pub fn ignore_reasons(binary: &TestBinary, names: &[String]) -> BTreeMap<String, Option<String>> {
    let mut reasons: BTreeMap<String, Option<String>> =
        names.iter().map(|n| (n.clone(), None)).collect();
    for chunk in chunks(names) {
        let Ok(output) = Command::new(&binary.executable)
            .args(["--exact", "--test-threads=1"])
            .args(&chunk)
            .current_dir(&binary.directory)
            .output()
        else {
            continue;
        };
        let mut parser = ProgressParser::new();
        for event in parser.feed(&output.stdout, Instant::now()) {
            if let Progress::Finished {
                name,
                outcome: Outcome::Ignored { reason },
                ..
            } = event
            {
                reasons.insert(name, reason);
            }
        }
    }
    reasons
}

/// The jobs that run `names` (one binary's tests of one tier, in libtest's
/// sorted order). The regular tier runs as one whole-binary job; ignored
/// tiers need name filters (the harness's `--ignored` also runs disabled
/// tests), so they run in command-line-sized chunks, each but the first
/// warmed up by the test just before it.
pub fn plan_jobs(binary: usize, names: &[String], ignored: bool) -> Vec<Job> {
    if !ignored {
        return if names.is_empty() {
            Vec::new()
        } else {
            vec![Job {
                binary,
                names: names.to_vec(),
                ignored,
                whole_binary: true,
                warm_up: None,
            }]
        };
    }
    let mut jobs = Vec::new();
    let mut offset: usize = 0;
    for chunk in chunks(names) {
        let warm_up = offset.checked_sub(1).map(|before| names[before].clone());
        offset += chunk.len();
        jobs.push(Job {
            binary,
            names: chunk,
            ignored,
            whole_binary: false,
            warm_up,
        });
    }
    jobs
}

/// A job running `name` alone (one of `names`, as for [`plan_jobs`]),
/// warmed up by the test before it, so it costs what it does in a chunk.
pub fn solo_job(binary: usize, names: &[String], name: &str, ignored: bool) -> Job {
    let position = names.iter().position(|other| other == name);
    Job {
        binary,
        names: vec![name.to_string()],
        ignored,
        whole_binary: false,
        warm_up: position
            .and_then(|position| position.checked_sub(1))
            .map(|before| names[before].clone()),
    }
}

/// Splits names into command-line-sized chunks (also portable to Windows'
/// command-line limit).
pub fn chunks(names: &[String]) -> Vec<Vec<String>> {
    const MAXIMUM_TESTS: usize = 64;
    const MAXIMUM_CHARACTERS: usize = 6_000;
    let mut chunks: Vec<Vec<String>> = Vec::new();
    let mut characters = 0;
    for name in names {
        let full = chunks.last().is_none_or(|chunk| {
            chunk.len() >= MAXIMUM_TESTS || characters + name.len() + 1 > MAXIMUM_CHARACTERS
        });
        if full {
            chunks.push(Vec::new());
            characters = 0;
        }
        characters += name.len() + 1;
        chunks.last_mut().expect("pushed above").push(name.clone());
    }
    chunks
}

/// Runs every job on `context.workers` worker threads, requeueing tests
/// left behind by a crashed process.
pub fn run_jobs(binaries: &[TestBinary], jobs: Vec<Job>, context: &RunContext) -> Vec<JobResult> {
    let groups = AtomicUsize::new(0);
    let mut results = Vec::new();
    let mut pending = jobs;
    while !pending.is_empty() {
        let queue = Mutex::new(VecDeque::from(std::mem::take(&mut pending)));
        let finished = Mutex::new(Vec::new());
        std::thread::scope(|scope| {
            for _ in 0..context.workers.max(1) {
                scope.spawn(|| {
                    loop {
                        let Some(job) = queue.lock().expect("queue").pop_front() else {
                            break;
                        };
                        let group = groups.fetch_add(1, Ordering::Relaxed);
                        let result = run_job(&binaries[job.binary], &job, group, context);
                        finished.lock().expect("results").push((job, result));
                    }
                });
            }
        });
        for (job, result) in finished.into_inner().expect("results") {
            let mut warm_up = result.retry_warm_up.clone();
            for names in chunks(&result.unfinished) {
                let next_warm_up = names.last().cloned();
                pending.push(Job {
                    binary: job.binary,
                    names,
                    ignored: job.ignored,
                    whole_binary: false,
                    warm_up: std::mem::replace(&mut warm_up, next_warm_up),
                });
            }
            results.push(result);
        }
    }
    results.sort_by_key(|result| result.group);
    results
}

fn run_job(binary: &TestBinary, job: &Job, group: usize, context: &RunContext) -> JobResult {
    let before = calibration::measure(context.calibration_runs);
    let measurements = context
        .measurements_directory
        .join(format!("{}-{group}.jsonl", std::process::id()));
    let _ = std::fs::remove_file(&measurements);
    let mut command = Command::new(&binary.executable);
    command.args(["--exact", "--test-threads=1"]);
    if job.ignored {
        command.arg("--ignored");
    }
    if !job.whole_binary {
        command.args(&job.warm_up).args(&job.names);
    }
    command
        .current_dir(&binary.directory)
        .env(MEASUREMENTS_VARIABLE, &measurements)
        .env("CARGO_MANIFEST_DIR", &binary.directory)
        .env("CARGO_PKG_NAME", &binary.package)
        .env_remove("RUST_TEST_THREADS")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    add_library_path(&mut command, &context.library_directories);

    let started = Instant::now();
    let mut parser = ProgressParser::new();
    let mut walls: BTreeMap<String, u64> = BTreeMap::new();
    let mut outcomes: Vec<(String, Outcome)> = Vec::new();
    let stderr_text = match command.spawn() {
        Ok(mut child) => {
            let mut stderr = child.stderr.take().expect("piped");
            let mut stdout = child.stdout.take().expect("piped");
            let child = Arc::new(Mutex::new(child));
            let timed_out = Arc::new(AtomicBool::new(false));
            let (progress, watched) = mpsc::channel::<()>();
            let watchdog = {
                let (child, timed_out, timeout) =
                    (Arc::clone(&child), Arc::clone(&timed_out), context.timeout);
                // Any finished test resets the clock; silence past the
                // timeout kills the process.
                std::thread::spawn(move || {
                    loop {
                        match watched.recv_timeout(timeout) {
                            Ok(()) => continue,
                            Err(mpsc::RecvTimeoutError::Disconnected) => break,
                            Err(mpsc::RecvTimeoutError::Timeout) => {
                                timed_out.store(true, Ordering::Relaxed);
                                let _ = child.lock().expect("child").kill();
                                break;
                            }
                        }
                    }
                })
            };
            let stderr_reader = std::thread::spawn(move || {
                let mut text = String::new();
                let _ = stderr.read_to_string(&mut text);
                text
            });
            let mut buffer = [0_u8; 8192];
            let mut last_event = started;
            let mut starts: BTreeMap<String, Instant> = BTreeMap::new();
            while let Ok(read) = stdout.read(&mut buffer) {
                if read == 0 {
                    break;
                }
                for event in parser.feed(&buffer[..read], Instant::now()) {
                    match event {
                        Progress::Started { name, at } => {
                            starts.insert(name, at);
                        }
                        Progress::Finished { name, outcome, at } => {
                            // A start that arrived together with its result
                            // began no later than the previous event.
                            let began = starts
                                .remove(&name)
                                .filter(|&began| began != at)
                                .unwrap_or(last_event);
                            walls.insert(name.clone(), nanoseconds(at - began));
                            outcomes.push((name, outcome));
                            last_event = at;
                            let _ = progress.send(());
                        }
                    }
                }
            }
            drop(progress);
            let _ = watchdog.join();
            let mut status = child
                .lock()
                .expect("child")
                .wait()
                .map(|status| status.to_string())
                .unwrap_or_default();
            if timed_out.load(Ordering::Relaxed) {
                status = format!(
                    "killed after {} s without progress",
                    context.timeout.as_secs()
                );
            }
            let stderr = stderr_reader.join().unwrap_or_default();
            format!(
                "{}\nthe test process ended ({status}) before finishing this test",
                stderr.trim()
            )
        }
        Err(error) => format!("cannot start {}: {error}", binary.executable.display()),
    };

    let records = read_records(&measurements);
    let _ = std::fs::remove_file(&measurements);
    let output = parser.output().to_string();
    let retry_warm_up = outcomes
        .iter()
        .rev()
        .find(|(_, outcome)| !matches!(outcome, Outcome::Ignored { .. }))
        .map(|(name, _)| name.clone());
    // Only this job's tests: not the warm-up, nor (whole binary) the ignored
    // tests the harness reports as skipped.
    let wanted: BTreeSet<&str> = job.names.iter().map(String::as_str).collect();
    let mut runs: Vec<TestRun> = outcomes
        .into_iter()
        .filter(|(name, _)| wanted.contains(name.as_str()))
        .map(|(name, outcome)| TestRun {
            failure_output: (outcome == Outcome::Failed)
                .then(|| failure_output(&output, &name))
                .flatten(),
            progress_wall_nanoseconds: walls.get(&name).copied(),
            record: records.get(&name).cloned(),
            name,
            outcome,
        })
        .collect();
    let finished: Vec<&str> = runs.iter().map(|run| run.name.as_str()).collect();
    // A crashed warm-up is not this job's failure: its tests rerun without
    // one (and the warm-up is reported by its own job).
    let warm_up = job.warm_up.as_deref().filter(|_| !job.whole_binary);
    let mut crashed = parser.running().map(str::to_string);
    let warm_up_crashed = crashed.is_some() && crashed.as_deref() == warm_up;
    if warm_up_crashed {
        crashed = None;
    }
    let mut unfinished: Vec<String> = job
        .names
        .iter()
        .filter(|name| {
            !finished.contains(&name.as_str()) && Some(name.as_str()) != crashed.as_deref()
        })
        .cloned()
        .collect();
    let crash_output = stderr_text.trim().to_string();
    if let Some(name) = crashed {
        runs.push(crashed_run(name, &crash_output));
    } else if !unfinished.is_empty() && runs.is_empty() && !warm_up_crashed {
        // Nothing ran at all: report rather than retry forever.
        runs.extend(
            unfinished
                .drain(..)
                .map(|name| crashed_run(name, &crash_output)),
        );
    }
    let process_growth_bytes = {
        let mut live: Vec<i64> = runs
            .iter()
            .filter_map(|r| r.record.as_ref())
            .map(|r| r.process_live_bytes)
            .collect();
        live.dedup();
        (live.len() >= 2).then(|| live[live.len() - 1] - live[0])
    };
    let after = calibration::measure(context.calibration_runs);
    JobResult {
        group,
        binary: job.binary,
        runs,
        calibration_nanoseconds: [before, after],
        unfinished,
        retry_warm_up,
        process_growth_bytes,
    }
}

fn crashed_run(name: String, output: &str) -> TestRun {
    let tail: Vec<&str> = output.lines().rev().take(30).collect();
    TestRun {
        name,
        outcome: Outcome::Crashed,
        progress_wall_nanoseconds: None,
        record: None,
        failure_output: Some(tail.into_iter().rev().collect::<Vec<_>>().join("\n")),
    }
}

/// Reads a measurements file, summing records of tests that used several
/// guards (peaks take the maximum).
pub fn read_records(path: &Path) -> BTreeMap<String, GuardRecord> {
    let text = std::fs::read_to_string(path).unwrap_or_default();
    let mut records: BTreeMap<String, GuardRecord> = BTreeMap::new();
    for record in text.lines().filter_map(GuardRecord::parse) {
        match records.get_mut(&record.test) {
            None => {
                records.insert(record.test.clone(), record);
            }
            Some(total) => {
                total.wall_nanoseconds += record.wall_nanoseconds;
                total.instructions = total
                    .instructions
                    .zip(record.instructions)
                    .map(|(a, b)| a + b);
                total.allocations += record.allocations;
                total.allocated_bytes += record.allocated_bytes;
                total.peak_heap_bytes = total.peak_heap_bytes.max(record.peak_heap_bytes);
                total.engine_peak_bytes =
                    max_option(total.engine_peak_bytes, record.engine_peak_bytes);
                total.engine_leaked_bytes =
                    match (total.engine_leaked_bytes, record.engine_leaked_bytes) {
                        (Some(a), Some(b)) => Some(a + b),
                        (a, b) => a.or(b),
                    };
                total.process_live_bytes = record.process_live_bytes;
            }
        }
    }
    records
}

fn max_option(a: Option<u64>, b: Option<u64>) -> Option<u64> {
    match (a, b) {
        (Some(a), Some(b)) => Some(a.max(b)),
        (a, b) => a.or(b),
    }
}

fn nanoseconds(duration: std::time::Duration) -> u64 {
    u64::try_from(duration.as_nanos()).unwrap_or(u64::MAX)
}

/// Adds directories to the platform's dynamic library search path, as
/// `cargo test` does (development builds link the engine dynamically).
fn add_library_path(command: &mut Command, directories: &[PathBuf]) {
    if directories.is_empty() {
        return;
    }
    let variable = if cfg!(target_os = "macos") {
        "DYLD_FALLBACK_LIBRARY_PATH"
    } else if cfg!(windows) {
        "PATH"
    } else {
        "LD_LIBRARY_PATH"
    };
    let mut paths: Vec<PathBuf> = directories.to_vec();
    if let Some(existing) = std::env::var_os(variable) {
        paths.extend(std::env::split_paths(&existing));
    }
    if let Ok(joined) = std::env::join_paths(paths) {
        command.env(variable, joined);
    }
}

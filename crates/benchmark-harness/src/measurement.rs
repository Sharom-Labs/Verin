//! Running child processes and combining what they measured.

use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

use verin_test_runner::statistics::median;
use serde_json::{Value, json};

/// What one measured region cost.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Sample {
    /// Retired instructions of the process across the region, where the
    /// platform exposes them (macOS on Apple Silicon today).
    pub instructions: Option<u64>,
    pub cycles: Option<u64>,
    pub cpu_nanoseconds: Option<u64>,
    pub wall_nanoseconds: u64,
    /// Engine-accounted bytes: the peak during the region above the level
    /// at its start (deterministic).
    pub engine_peak_bytes: u64,
}

/// One workload as measured by one child process.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct ChildWorkload {
    pub samples: Vec<Sample>,
    pub result: Option<String>,
    pub error: Option<String>,
}

/// What one child process reported.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct ChildRun {
    /// Empty regions: the measurement floor of this process.
    pub floor: Vec<Sample>,
    pub threads: Option<usize>,
    pub workloads: BTreeMap<String, ChildWorkload>,
}

/// One sample as a child prints it (read back by [`parse_child_output`]).
pub fn sample_json(sample: &Sample) -> Value {
    json!({
        "instructions": sample.instructions,
        "cycles": sample.cycles,
        "cpu_nanoseconds": sample.cpu_nanoseconds,
        "wall_nanoseconds": sample.wall_nanoseconds,
        "engine_peak_bytes": sample.engine_peak_bytes,
    })
}

fn sample(value: &Value) -> Sample {
    let number = |field: &str| value.get(field).and_then(Value::as_u64);
    Sample {
        instructions: number("instructions"),
        cycles: number("cycles"),
        cpu_nanoseconds: number("cpu_nanoseconds"),
        wall_nanoseconds: number("wall_nanoseconds").unwrap_or(0),
        engine_peak_bytes: number("engine_peak_bytes").unwrap_or(0),
    }
}

fn samples(value: Option<&Value>) -> Vec<Sample> {
    value
        .and_then(Value::as_array)
        .map(|items| items.iter().map(sample).collect())
        .unwrap_or_default()
}

/// Parses a child's output lines.
pub fn parse_child_output(output: &str) -> Result<ChildRun, String> {
    let mut run = ChildRun::default();
    for line in output.lines().filter(|line| !line.trim().is_empty()) {
        let value: Value = serde_json::from_str(line)
            .map_err(|error| format!("unreadable child output {line:?}: {error}"))?;
        if let Some(floor) = value.get("floor") {
            run.floor = samples(Some(floor));
            run.threads = value
                .get("threads")
                .and_then(Value::as_u64)
                .and_then(|n| usize::try_from(n).ok());
            continue;
        }
        let id = value
            .get("id")
            .and_then(Value::as_str)
            .ok_or_else(|| format!("child output without an id: {line}"))?;
        run.workloads.insert(
            id.to_string(),
            ChildWorkload {
                samples: samples(value.get("samples")),
                result: value
                    .get("result")
                    .and_then(Value::as_str)
                    .map(str::to_string),
                error: value
                    .get("error")
                    .and_then(Value::as_str)
                    .map(str::to_string),
            },
        );
    }
    Ok(run)
}

/// Runs `executable child` on `ids` with the disk cache off.
pub fn run_child(
    executable: &Path,
    ids: &[String],
    repeats: usize,
    threads: Option<usize>,
) -> Result<ChildRun, String> {
    let mut command = Command::new(executable);
    if let Some(threads) = threads {
        command.env("VERIN_BENCH_THREADS", threads.to_string());
    } else {
        command.env_remove("VERIN_BENCH_THREADS");
    }
    let output = command
        .arg("child")
        .arg(repeats.to_string())
        .args(ids)
        .env("VERIN_CACHE", "off")
        .output()
        .map_err(|error| format!("cannot start {}: {error}", executable.display()))?;
    if !output.status.success() {
        return Err(format!(
            "{} child failed ({}): {}",
            executable.display(),
            output.status,
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    let run = parse_child_output(&String::from_utf8_lossy(&output.stdout))?;
    if threads.is_some() && run.threads != threads {
        return Err(format!("{} did not honor --threads", executable.display()));
    }
    Ok(run)
}

/// One workload's measurements over every process of one build.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Aggregate {
    /// Median over all samples, after subtracting each process's floor.
    pub instructions: Option<u64>,
    /// The median of each process (floor subtracted).
    pub process_instructions: Vec<u64>,
    pub cycles: Option<u64>,
    pub cpu_nanoseconds: Option<u64>,
    /// Median raw wall time, floor subtracted (uncalibrated).
    pub wall_nanoseconds: Option<u64>,
    pub engine_peak_bytes: Option<u64>,
    pub samples: usize,
    /// The result text every process agreed on, or the first one.
    pub result: Option<String>,
    /// Set when a process failed, or processes disagreed on the result.
    pub error: Option<String>,
}

impl Aggregate {
    /// CPU time / wall time / configured thread budget. This may exceed
    /// one on very small regions due to counter granularity.
    pub fn parallel_efficiency(&self, threads: usize) -> Option<f64> {
        let wall = self.wall_nanoseconds.filter(|&wall| wall > 0)?;
        Some(self.cpu_nanoseconds? as f64 / wall as f64 / threads as f64)
    }

    /// Relative spread of the per-process medians: (max - min) / median.
    pub fn process_spread(&self) -> Option<f64> {
        let middle = median(&self.process_instructions)?;
        let low = *self.process_instructions.iter().min()?;
        let high = *self.process_instructions.iter().max()?;
        (middle > 0).then(|| (high - low) as f64 / middle as f64)
    }

    /// Instructions per cycle, a check that the core ran at full speed.
    pub fn instructions_per_cycle(&self) -> Option<f64> {
        let cycles = self.cycles.filter(|&cycles| cycles > 0)?;
        Some(self.instructions? as f64 / cycles as f64)
    }
}

fn floor_of(floor: &[Sample], pick: impl Fn(&Sample) -> Option<u64>) -> u64 {
    let values: Vec<u64> = floor.iter().filter_map(&pick).collect();
    median(&values).unwrap_or(0)
}

/// Combines one workload's measurements from several processes.
pub fn aggregate(id: &str, runs: &[ChildRun]) -> Aggregate {
    let mut all = Aggregate::default();
    let (mut instructions, mut cycles, mut walls, mut engine) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let mut cpu = Vec::new();
    for run in runs {
        let Some(workload) = run.workloads.get(id) else {
            all.error
                .get_or_insert_with(|| "a process did not run it".to_string());
            continue;
        };
        if let Some(error) = &workload.error {
            all.error.get_or_insert_with(|| error.clone());
        }
        match (&all.result, &workload.result) {
            (None, Some(result)) => all.result = Some(result.clone()),
            (Some(first), Some(result)) if first != result => {
                all.error
                    .get_or_insert_with(|| "processes disagreed on the result".to_string());
            }
            _ => {}
        }
        let floor_instructions = floor_of(&run.floor, |s| s.instructions);
        let floor_cycles = floor_of(&run.floor, |s| s.cycles);
        let floor_cpu = floor_of(&run.floor, |s| s.cpu_nanoseconds);
        let floor_wall = floor_of(&run.floor, |s| Some(s.wall_nanoseconds));
        let mut process = Vec::new();
        for sample in &workload.samples {
            if let Some(count) = sample.instructions {
                let net = count.saturating_sub(floor_instructions);
                instructions.push(net);
                process.push(net);
            }
            if let Some(count) = sample.cycles {
                cycles.push(count.saturating_sub(floor_cycles));
            }
            if let Some(time) = sample.cpu_nanoseconds {
                cpu.push(time.saturating_sub(floor_cpu));
            }
            walls.push(sample.wall_nanoseconds.saturating_sub(floor_wall));
            engine.push(sample.engine_peak_bytes);
            all.samples += 1;
        }
        if let Some(middle) = median(&process) {
            all.process_instructions.push(middle);
        }
    }
    all.instructions = median(&instructions);
    all.cycles = median(&cycles);
    all.cpu_nanoseconds = median(&cpu);
    all.wall_nanoseconds = median(&walls);
    all.engine_peak_bytes = median(&engine);
    all
}

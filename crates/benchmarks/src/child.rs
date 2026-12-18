//! Child mode: runs workloads in this process and prints one JSON line per
//! workload. The runner starts children (of this build or another, for a
//! paired comparison) and reads their lines.

use verin_benchmark_harness::measurement::sample_json;
use serde_json::{Value, json};

use crate::programs;
use crate::session;

/// Runs each workload `repeats` times (each in a fresh workspace) after one
/// unmeasured warm-up run, plus the empty program for the measurement
/// floor, and prints the JSON lines. No ids means every program.
pub fn run(ids: &[String], repeats: usize) -> Result<(), String> {
    let threads = match std::env::var("VERIN_BENCH_THREADS") {
        Ok(value) => value
            .parse::<usize>()
            .ok()
            .filter(|&value| value > 0)
            .ok_or("VERIN_BENCH_THREADS must be a positive whole number")?,
        Err(std::env::VarError::NotPresent) => verin::Settings::default().threads,
        Err(_) => return Err("VERIN_BENCH_THREADS is not valid UTF-8".into()),
    };
    let every: Vec<String>;
    let ids = if ids.is_empty() {
        every = programs::programs().into_iter().map(|(id, _)| id).collect();
        &every
    } else {
        ids
    };
    let floor: Vec<Value> = (0..repeats.max(1) * 3)
        .map(|_| {
            session::execute_with_threads(session::empty, threads)
                .map(|execution| sample_json(&execution.sample))
        })
        .collect::<Result<_, _>>()?;
    println!("{}", json!({"floor": floor, "threads": threads}));
    for id in ids {
        let Some(program) = programs::program(id) else {
            println!(
                "{}",
                json!({"id": id, "error": "no program with this id in this build"})
            );
            continue;
        };
        let mut samples = Vec::with_capacity(repeats);
        let mut result = None;
        let mut error = None;
        for repeat in 0..=repeats {
            match session::execute_with_threads(program, threads) {
                Ok(execution) => {
                    if repeat > 0 {
                        samples.push(sample_json(&execution.sample));
                    }
                    result.get_or_insert(execution.result);
                }
                Err(message) => {
                    error = Some(message);
                    break;
                }
            }
        }
        println!(
            "{}",
            json!({"id": id, "samples": samples, "result": result, "error": error})
        );
    }
    Ok(())
}

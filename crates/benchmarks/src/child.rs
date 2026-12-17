//! Child mode: runs workloads in this process and prints one JSON line per
//! workload. The runner starts children (of this build or another, for a
//! paired comparison) and reads their lines.

use serde_json::{Value, json};

use crate::programs;
use crate::session::{self, Sample};

fn sample_json(sample: &Sample) -> Value {
    json!({
        "instructions": sample.instructions,
        "cycles": sample.cycles,
        "wall_nanoseconds": sample.wall_nanoseconds,
        "engine_peak_bytes": sample.engine_peak_bytes,
    })
}

/// Runs each workload `repeats` times (each in a fresh workspace) after one
/// unmeasured warm-up run, plus the empty program for the measurement
/// floor, and prints the JSON lines. No ids means every program.
pub fn run(ids: &[String], repeats: usize) -> Result<(), String> {
    let every: Vec<String>;
    let ids = if ids.is_empty() {
        every = programs::programs().into_iter().map(|(id, _)| id).collect();
        &every
    } else {
        ids
    };
    let floor: Vec<Value> = (0..repeats.max(1) * 3)
        .map(|_| session::execute(session::empty).map(|execution| sample_json(&execution.sample)))
        .collect::<Result<_, _>>()?;
    println!("{}", json!({"floor": floor}));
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
            match session::execute(program) {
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

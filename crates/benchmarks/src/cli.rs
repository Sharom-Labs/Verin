//! The `verin-benchmarks` command.

use std::process::ExitCode;

use serde_json::json;

use verin_benchmark_harness::definitions::Expected;
use verin_benchmark_harness::options::{Options, USAGE};
use verin_benchmark_harness::runner;

use crate::{child, programs, session};

pub fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match arguments.first().map(String::as_str) {
        // Internal: `child REPEATS ID...`, started by the runner.
        Some("child") => {
            let repeats = arguments.get(1).and_then(|n| n.parse().ok()).unwrap_or(1);
            match child::run(&arguments[2.min(arguments.len())..], repeats) {
                Ok(()) => ExitCode::SUCCESS,
                Err(message) => {
                    eprintln!("verin-benchmarks child: {message}");
                    ExitCode::FAILURE
                }
            }
        }
        // `expected [TEXT]`: each program's result and the `expected` entry
        // to store once the result has been verified independently.
        Some("expected") => {
            for (id, program) in programs::programs() {
                if arguments
                    .get(1)
                    .is_some_and(|text| !id.contains(text.as_str()))
                {
                    continue;
                }
                let entry = match session::execute(program) {
                    Ok(execution) => Expected::of(&execution.result).to_json(),
                    Err(error) => json!({ "error": error }),
                };
                println!("{}", json!({ "id": id, "expected": entry }));
            }
            ExitCode::SUCCESS
        }
        _ => {
            let options = match Options::parse(arguments) {
                Ok(options) => options,
                Err(message) => {
                    if !message.is_empty() {
                        eprintln!("verin-benchmarks: {message}\n");
                    }
                    eprint!("{USAGE}");
                    return ExitCode::from(2);
                }
            };
            let ids: Vec<String> = programs::programs().into_iter().map(|(id, _)| id).collect();
            match runner::run(&options, &ids, verin::Settings::default().threads) {
                Ok(false) => ExitCode::SUCCESS,
                Ok(true) => ExitCode::FAILURE,
                Err(message) => {
                    eprintln!("verin-benchmarks: {message}");
                    ExitCode::from(2)
                }
            }
        }
    }
}

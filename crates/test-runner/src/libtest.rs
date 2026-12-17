//! Reading the standard test harness's output: test lists and the progress
//! lines of a run with one test thread.

use std::time::Instant;

/// How one test ended, as the harness reported it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Passed,
    Failed,
    /// Ignored by `#[ignore]`, with its reason if one was given.
    Ignored {
        reason: Option<String>,
    },
    /// The process died while this test was running.
    Crashed,
}

impl Outcome {
    pub fn name(&self) -> &'static str {
        match self {
            Outcome::Passed => "passed",
            Outcome::Failed => "failed",
            Outcome::Ignored { .. } => "ignored",
            Outcome::Crashed => "crashed",
        }
    }
}

/// Parses `--list --format terse` output into test names (benchmarks
/// excluded).
pub fn parse_list(output: &str) -> Vec<String> {
    output
        .lines()
        .filter_map(|line| line.strip_suffix(": test"))
        .map(str::to_string)
        .collect()
}

/// A progress event, timestamped when its bytes arrived.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Progress {
    Started {
        name: String,
        at: Instant,
    },
    Finished {
        name: String,
        outcome: Outcome,
        at: Instant,
    },
}

/// Turns a stream of harness output (pretty format, one test thread) into
/// progress events. The harness flushes `test NAME ... ` before running the
/// test and the result after, so feeding bytes as they arrive times each
/// test from outside (a fallback for tests without a measurement guard).
#[derive(Debug, Default)]
pub struct ProgressParser {
    partial: String,
    started: Option<String>,
    output: String,
}

impl ProgressParser {
    pub fn new() -> ProgressParser {
        ProgressParser::default()
    }

    /// Feeds bytes received at `now`; returns the events they complete.
    pub fn feed(&mut self, bytes: &[u8], now: Instant) -> Vec<Progress> {
        let text = String::from_utf8_lossy(bytes);
        self.output.push_str(&text);
        self.partial.push_str(&text);
        let mut events = Vec::new();
        while let Some(end) = self.partial.find('\n') {
            let line: String = self.partial.drain(..=end).collect();
            self.complete_line(line.trim_end_matches(['\n', '\r']), now, &mut events);
        }
        if self.started.is_none()
            && let Some(name) = self
                .partial
                .strip_prefix("test ")
                .and_then(|rest| rest.strip_suffix(" ... "))
        {
            let name = test_name(name);
            self.started = Some(name.clone());
            events.push(Progress::Started { name, at: now });
        }
        events
    }

    /// Everything fed so far.
    pub fn output(&self) -> &str {
        &self.output
    }

    /// The test that started and has not finished (the culprit if the
    /// process died).
    pub fn running(&self) -> Option<&str> {
        self.started.as_deref()
    }

    fn complete_line(&mut self, line: &str, now: Instant, events: &mut Vec<Progress>) {
        let Some((name, result)) = line
            .strip_prefix("test ")
            .and_then(|rest| rest.split_once(" ... "))
        else {
            return;
        };
        let name = test_name(name);
        let outcome = match result {
            "ok" => Outcome::Passed,
            "FAILED" => Outcome::Failed,
            "ignored" => Outcome::Ignored { reason: None },
            other => match other.strip_prefix("ignored, ") {
                Some(reason) => Outcome::Ignored {
                    reason: Some(reason.to_string()),
                },
                None => return,
            },
        };
        if self.started.take().as_deref() != Some(name.as_str()) {
            events.push(Progress::Started {
                name: name.clone(),
                at: now,
            });
        }
        events.push(Progress::Finished {
            name,
            outcome,
            at: now,
        });
    }
}

fn test_name(shown: &str) -> String {
    shown
        .strip_suffix(" - should panic")
        .unwrap_or(shown)
        .to_string()
}

/// The captured output the harness printed for a failed test, if any.
pub fn failure_output(output: &str, name: &str) -> Option<String> {
    let header = format!("---- {name} stdout ----");
    let start = output.find(&header)? + header.len();
    let rest = &output[start..];
    let end = [rest.find("\n---- "), rest.find("\nfailures:")]
        .into_iter()
        .flatten()
        .min()
        .unwrap_or(rest.len());
    Some(rest[..end].trim().to_string())
}

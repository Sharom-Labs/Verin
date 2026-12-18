//! The run's results: a concise summary for people and a JSON report for
//! tools.

use std::fmt::Write;

use serde_json::{Value, json};

use crate::classification::{ContentionEstimate, Finding, Policy};
use crate::libtest::Outcome;
use crate::measurement::{Metric, Observation, TestKey, Tier};

/// Everything known about one test after the run.
#[derive(Clone, Debug, PartialEq)]
pub struct TestReport {
    pub key: TestKey,
    pub outcome: Outcome,
    pub observation: Observation,
    /// How many runs the median is over.
    pub runs: usize,
    pub findings: Vec<Finding>,
    pub failure_output: Option<String>,
}

impl TestReport {
    pub fn fails(&self, policy: &Policy) -> bool {
        matches!(self.outcome, Outcome::Failed | Outcome::Crashed)
            || self.findings.iter().any(|f| f.fails(policy))
    }
}

/// The whole run.
#[derive(Clone, Debug, PartialEq)]
pub struct RunReport {
    pub tier: Tier,
    /// What was selected, for example `all crates` or `changed since main`.
    pub scope: String,
    pub packages: Vec<String>,
    pub tests: Vec<TestReport>,
    /// Ignored tests outside the run's tier: id and ignore reason.
    pub skipped: Vec<(String, Option<String>)>,
    pub contention: ContentionEstimate,
    pub instruction_counts: bool,
    pub build_milliseconds: u64,
    pub edit_to_test_milliseconds: u64,
    /// Set when edit-to-test time rose beyond tolerance: the recent median.
    pub edit_to_test_slide_from: Option<u64>,
    pub notes: Vec<String>,
}

impl RunReport {
    pub fn failed(&self, policy: &Policy) -> bool {
        self.tests.iter().any(|test| test.fails(policy))
    }

    fn count(&self, outcome: &str) -> usize {
        self.tests
            .iter()
            .filter(|test| test.outcome.name() == outcome)
            .count()
    }

    pub fn to_json(&self, policy: &Policy) -> Value {
        let tests: Vec<Value> = self
            .tests
            .iter()
            .map(|test| {
                let metrics = &test.observation.metrics;
                let mut measured = serde_json::Map::new();
                for metric in Metric::ALL {
                    measured.insert(metric.name().to_string(), json!(metric.of(metrics)));
                }
                json!({
                    "id": test.key.id(),
                    "package": test.key.package,
                    "target": test.key.target,
                    "name": test.key.name,
                    "tier": test.observation.tier.name(),
                    "outcome": test.outcome.name(),
                    "fails": test.fails(policy),
                    "runs": test.runs,
                    "raw_wall_nanoseconds": test.observation.raw_wall_nanoseconds,
                    "contention": test.observation.contention,
                    "measured": test.observation.measured,
                    "metrics": measured,
                    "engine_leaked_bytes": test.observation.engine_leaked_bytes,
                    "findings": test.findings.iter().map(finding_json).collect::<Vec<_>>(),
                    "failure_output": test.failure_output,
                })
            })
            .collect();
        json!({
            "version": 1,
            "tier": self.tier.name(),
            "scope": self.scope,
            "packages": self.packages,
            "failed": self.failed(policy),
            "counts": {
                "passed": self.count("passed"),
                "failed": self.count("failed"),
                "crashed": self.count("crashed"),
                "skipped": self.skipped.len(),
            },
            "budget_nanoseconds": policy.budget_nanoseconds,
            "contention": {
                "calibration_factor": self.contention.calibration_factor,
                "mass_ratio": self.contention.mass_ratio,
                "slowed_fraction": self.contention.slowed_fraction,
                "contended": self.contention.contended,
                "slowdown": self.contention.slowdown(),
            },
            "instruction_counts": self.instruction_counts,
            "build_milliseconds": self.build_milliseconds,
            "edit_to_test_milliseconds": self.edit_to_test_milliseconds,
            "edit_to_test_slide_from": self.edit_to_test_slide_from,
            "skipped": self.skipped.iter().map(|(id, reason)| json!({"id": id, "reason": reason})).collect::<Vec<_>>(),
            "notes": self.notes,
            "tests": tests,
        })
    }

    /// The concise human summary.
    pub fn summary(&self, policy: &Policy) -> String {
        let mut out = String::new();
        let _ = writeln!(
            out,
            "\n{} tier, {} ({} crates)",
            self.tier.name(),
            self.scope,
            self.packages.len()
        );
        let _ = writeln!(
            out,
            "  {} passed, {} failed, {} crashed, {} skipped (other tier or disabled)",
            self.count("passed"),
            self.count("failed"),
            self.count("crashed"),
            self.skipped.len()
        );
        let mut edit = format!(
            "  edit-to-test {} (build {})",
            seconds(self.edit_to_test_milliseconds),
            seconds(self.build_milliseconds)
        );
        if let Some(typical) = self.edit_to_test_slide_from {
            let _ = write!(edit, "  ROSE from a recent median of {}", seconds(typical));
        }
        let _ = writeln!(out, "{edit}");
        let contention = &self.contention;
        let _ = writeln!(
            out,
            "  machine: {} (calibration {:.2}x, tests {:.2}x){}",
            if contention.contended {
                "CONTENDED, speed findings are not failures"
            } else {
                "quiet"
            },
            contention.calibration_factor,
            contention.mass_ratio.unwrap_or(1.0),
            if self.instruction_counts {
                ""
            } else {
                "; no instruction counts on this platform (wall time only)"
            }
        );

        let mut timed: Vec<&TestReport> = self
            .tests
            .iter()
            .filter(|t| t.outcome == Outcome::Passed)
            .collect();
        timed.sort_by_key(|t| {
            std::cmp::Reverse(t.observation.metrics.wall_nanoseconds.unwrap_or(0))
        });
        if !timed.is_empty() {
            let _ = writeln!(out, "slowest (calibrated median):");
            for test in timed.iter().take(10) {
                let wall = test.observation.metrics.wall_nanoseconds.unwrap_or(0);
                let runs = if test.runs > 1 {
                    format!("  (median of {})", test.runs)
                } else {
                    String::new()
                };
                let _ = writeln!(out, "  {:>10}  {}{runs}", duration(wall), test.key.id());
            }
        }
        let mut memory: Vec<&TestReport> = self
            .tests
            .iter()
            .filter(|t| t.observation.metrics.peak_heap_bytes.is_some())
            .collect();
        memory.sort_by_key(|t| {
            let metrics = &t.observation.metrics;
            std::cmp::Reverse(
                metrics
                    .peak_heap_bytes
                    .unwrap_or(0)
                    .max(metrics.engine_peak_bytes.unwrap_or(0)),
            )
        });
        if !memory.is_empty() {
            let _ = writeln!(
                out,
                "largest memory (peak heap / peak engine / allocations):"
            );
            for test in memory.iter().take(5) {
                let metrics = &test.observation.metrics;
                let _ = writeln!(
                    out,
                    "  {:>10} / {:>10} / {:>7}  {}",
                    bytes(metrics.peak_heap_bytes.unwrap_or(0)),
                    metrics
                        .engine_peak_bytes
                        .map_or_else(|| "-".to_string(), bytes),
                    metrics.allocations.unwrap_or(0),
                    test.key.id()
                );
            }
        }

        let failing: Vec<&TestReport> = self.tests.iter().filter(|t| t.fails(policy)).collect();
        if !failing.is_empty() {
            let _ = writeln!(out, "FAILURES:");
            for test in failing {
                let mut reasons: Vec<String> = Vec::new();
                if matches!(test.outcome, Outcome::Failed | Outcome::Crashed) {
                    reasons.push(test.outcome.name().to_string());
                }
                reasons.extend(
                    test.findings
                        .iter()
                        .filter(|f| f.fails(policy))
                        .map(describe),
                );
                let _ = writeln!(out, "  {}: {}", test.key.id(), reasons.join("; "));
                if let Some(output) = &test.failure_output {
                    for line in output.lines().take(15) {
                        let _ = writeln!(out, "      {line}");
                    }
                }
            }
        }
        let flagged = self.listed(policy, |f| f.is_regression() && !f.fails(policy));
        if !flagged.is_empty() {
            let _ = writeln!(out, "regressions (flagged):\n{flagged}");
        }
        let contended = self.listed(policy, |f| {
            matches!(
                f,
                Finding::Contended { .. } | Finding::ContendedBudget { .. }
            )
        });
        if !contended.is_empty() {
            let _ = writeln!(out, "slower but explained by contention:\n{contended}");
        }
        let unmeasured = self
            .tests
            .iter()
            .filter(|t| !t.observation.measured)
            .count();
        if unmeasured > 0 {
            let _ = writeln!(
                out,
                "  note: {unmeasured} tests have no measurement guard (verin_test_support::start): wall time only"
            );
        }
        let new = self
            .tests
            .iter()
            .filter(|t| t.findings.contains(&Finding::NewTest))
            .count();
        if new > 0 {
            let _ = writeln!(out, "  note: {new} tests had no baseline yet");
        }
        for note in &self.notes {
            let _ = writeln!(out, "  note: {note}");
        }
        let _ = writeln!(out, "{}", if self.failed(policy) { "FAILED" } else { "ok" });
        out
    }

    fn listed(&self, _policy: &Policy, keep: impl Fn(&Finding) -> bool) -> String {
        let mut out = String::new();
        for test in &self.tests {
            for finding in test.findings.iter().filter(|f| keep(f)) {
                let _ = writeln!(out, "  {}: {}", test.key.id(), describe(finding));
            }
        }
        out.trim_end().to_string()
    }
}

/// One finding in words.
pub fn describe(finding: &Finding) -> String {
    match finding {
        Finding::OverBudget {
            calibrated_nanoseconds,
            budget_nanoseconds,
        } => format!(
            "median {} over the {} budget (move it to a slower tier or make it faster)",
            duration(*calibrated_nanoseconds),
            duration(*budget_nanoseconds)
        ),
        Finding::ContendedBudget {
            calibrated_nanoseconds,
            budget_nanoseconds,
        } => format!(
            "median {} over the {} budget during measured contention",
            duration(*calibrated_nanoseconds),
            duration(*budget_nanoseconds)
        ),
        Finding::OverCeiling {
            metric,
            value,
            ceiling,
        } => {
            format!(
                "{} {} over the {} ceiling",
                metric.name(),
                bytes(*value),
                bytes(*ceiling)
            )
        }
        Finding::EngineLeak { bytes: leaked } => {
            format!("leaked {} engine-accounted", bytes(*leaked))
        }
        Finding::InstructionRegression { baseline, current } => format!(
            "instructions {} -> {} (+{:.1}%)",
            thousands(*baseline),
            thousands(*current),
            percent(*current, *baseline)
        ),
        Finding::LoneSlowdown {
            ratio,
            neighbor_ratio,
        } => {
            format!("{ratio:.2}x slower while its neighbors were {neighbor_ratio:.2}x")
        }
        Finding::Contended { ratio } => {
            format!("{ratio:.2}x slower, instructions or neighbors say contention")
        }
        Finding::MemoryRegression {
            metric,
            baseline,
            current,
        } => format!(
            "{} {} -> {} (+{:.1}%)",
            metric.name(),
            thousands(*baseline),
            thousands(*current),
            percent(*current, *baseline)
        ),
        Finding::NewTest => "no baseline yet".to_string(),
        Finding::Unmeasured => "no measurement guard".to_string(),
    }
}

fn finding_json(finding: &Finding) -> Value {
    json!({"kind": finding.kind(), "description": describe(finding)})
}

fn percent(current: u64, baseline: u64) -> f64 {
    if baseline == 0 {
        100.0
    } else {
        (current as f64 / baseline as f64 - 1.0) * 100.0
    }
}

/// `1,234,567`.
pub fn thousands(value: u64) -> String {
    let digits = value.to_string();
    let mut out = String::new();
    for (index, digit) in digits.chars().enumerate() {
        if index > 0 && (digits.len() - index).is_multiple_of(3) {
            out.push(',');
        }
        out.push(digit);
    }
    out
}

/// `812.3 us`, `1.42 ms`, `3.10 s`.
pub fn duration(nanoseconds: u64) -> String {
    match nanoseconds {
        n if n < 1_000 => format!("{n} ns"),
        n if n < 1_000_000 => format!("{:.1} us", n as f64 / 1e3),
        n if n < 1_000_000_000 => format!("{:.2} ms", n as f64 / 1e6),
        n => format!("{:.2} s", n as f64 / 1e9),
    }
}

fn seconds(milliseconds: u64) -> String {
    format!("{:.1} s", milliseconds as f64 / 1e3)
}

/// `512 B`, `12.0 KiB`, `3.5 MiB`.
pub fn bytes(value: u64) -> String {
    match value {
        v if v < 1 << 10 => format!("{v} B"),
        v if v < 1 << 20 => format!("{:.1} KiB", v as f64 / 1024.0),
        v => format!("{:.1} MiB", v as f64 / (1024.0 * 1024.0)),
    }
}

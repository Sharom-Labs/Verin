//! Per-machine baselines: a rolling window of recent samples per test and
//! metric, summarized per metric by how reproducible it is (see
//! [`TestBaseline::summary`]).
//!
//! Stored as JSON in the git common directory
//! (`<git-common-dir>/cedar-test-baselines/<machine>.json`): never
//! committed (numbers are machine-specific), shared by every worktree of the
//! clone (lanes compare against the same main), and untouched by
//! `cargo clean`.

use std::collections::BTreeMap;

use serde_json::{Map, Value, json};

use crate::measurement::{Metric, Metrics};
use crate::statistics::median;

/// Samples kept per test and metric.
pub const WINDOW: usize = 9;
/// Instruction samples the baseline is the median of (the latest).
pub const RECENT_INSTRUCTIONS: usize = 3;
/// Calibration and edit-to-test samples kept.
pub const HISTORY: usize = 20;

/// How a run updates baselines.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UpdateMode {
    /// Append every passing test's sample (runs on main).
    Rolling,
    /// Replace every passing test's samples with this run's (runs on main
    /// after a change that moves all numbers at once, such as a build
    /// profile), so the baselines switch in one run instead of a window.
    Restart,
    /// Record missing baselines (including new metrics for an existing
    /// test). A branch never moves main's existing numbers.
    NewTestsOnly,
    Never,
}

/// One test's recent samples, per metric.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TestBaseline {
    samples: BTreeMap<&'static str, Vec<u64>>,
}

impl TestBaseline {
    /// What a run is compared against, per metric, from the samples:
    ///
    /// - memory metrics are exactly reproducible, so the latest sample: a
    ///   change landed on main is the baseline from the next run on, instead
    ///   of flagging in every lane until most of the window has caught up;
    /// - instructions vary by a few percent (kernel work counted with the
    ///   process), so the median of the latest [`RECENT_INSTRUCTIONS`];
    /// - wall time is noisy, so the median of the whole window.
    pub fn summary(&self) -> Metrics {
        let mut metrics = Metrics::default();
        for metric in Metric::ALL {
            let samples = self.samples(metric);
            let value = if Metric::MEMORY.contains(&metric) {
                samples.last().copied()
            } else if metric == Metric::Instructions {
                median(&samples[samples.len().saturating_sub(RECENT_INSTRUCTIONS)..])
            } else {
                median(samples)
            };
            metric.set(&mut metrics, value);
        }
        metrics
    }

    /// Adds one sample of each known metric, keeping the last `WINDOW`.
    pub fn push(&mut self, metrics: &Metrics) {
        for metric in Metric::ALL {
            if let Some(value) = metric.of(metrics) {
                push_bounded(
                    self.samples.entry(metric.name()).or_default(),
                    value,
                    WINDOW,
                );
            }
        }
    }

    /// Fill gaps, e.g. when a test that recorded only wall time gains a
    /// guard. Keep all previously sampled metrics unchanged.
    fn fill_missing(&mut self, metrics: &Metrics) {
        for metric in Metric::ALL {
            if let Some(value) = metric.of(metrics) {
                self.samples
                    .entry(metric.name())
                    .or_insert_with(|| vec![value]);
            }
        }
    }

    /// The samples recorded for `metric`, oldest first.
    pub fn samples(&self, metric: Metric) -> &[u64] {
        self.samples.get(metric.name()).map_or(&[], Vec::as_slice)
    }
}

/// All baselines of one machine.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BaselineStore {
    pub machine: String,
    pub tests: BTreeMap<String, TestBaseline>,
    /// Best calibration time of each recent run, in nanoseconds.
    pub calibration_nanoseconds: Vec<u64>,
    /// Recent edit-to-test times per scope (for example `regular:all`).
    pub edit_to_test_milliseconds: BTreeMap<String, Vec<u64>>,
}

impl BaselineStore {
    pub fn new(machine: &str) -> BaselineStore {
        BaselineStore {
            machine: machine.to_string(),
            ..BaselineStore::default()
        }
    }

    /// The calibration time of a quiet machine: the fastest recent run.
    pub fn calibration_reference(&self) -> Option<u64> {
        self.calibration_nanoseconds.iter().copied().min()
    }

    pub fn summary(&self, test_id: &str) -> Option<Metrics> {
        self.tests.get(test_id).map(TestBaseline::summary)
    }

    /// Records one run's passing tests.
    pub fn update<'a>(
        &mut self,
        results: impl IntoIterator<Item = (&'a str, &'a Metrics)>,
        mode: UpdateMode,
    ) {
        for (test_id, metrics) in results {
            match mode {
                UpdateMode::Never => return,
                UpdateMode::NewTestsOnly => self
                    .tests
                    .entry(test_id.to_string())
                    .or_default()
                    .fill_missing(metrics),
                UpdateMode::Restart => {
                    let mut fresh = TestBaseline::default();
                    fresh.push(metrics);
                    self.tests.insert(test_id.to_string(), fresh);
                }
                UpdateMode::Rolling => self
                    .tests
                    .entry(test_id.to_string())
                    .or_default()
                    .push(metrics),
            }
        }
    }

    /// Forgets tests of `packages` that are no longer listed (deleted or
    /// renamed), so baselines do not accumulate forever.
    pub fn forget_unlisted(
        &mut self,
        packages: &[String],
        listed: &std::collections::BTreeSet<String>,
    ) {
        self.tests.retain(|id, _| {
            let package = id.split('/').next().unwrap_or("");
            !packages.iter().any(|p| p == package) || listed.contains(id)
        });
    }

    pub fn record_calibration(&mut self, nanoseconds: u64) {
        push_bounded(&mut self.calibration_nanoseconds, nanoseconds, HISTORY);
    }

    pub fn record_edit_to_test(&mut self, scope: &str, milliseconds: u64) {
        push_bounded(
            self.edit_to_test_milliseconds
                .entry(scope.to_string())
                .or_default(),
            milliseconds,
            HISTORY,
        );
    }

    pub fn to_json(&self) -> Value {
        let tests: Map<String, Value> = self
            .tests
            .iter()
            .map(|(id, baseline)| {
                let samples: Map<String, Value> = baseline
                    .samples
                    .iter()
                    .map(|(metric, values)| (metric.to_string(), json!(values)))
                    .collect();
                (id.clone(), Value::Object(samples))
            })
            .collect();
        json!({
            "version": 1,
            "machine": self.machine,
            "calibration_nanoseconds": self.calibration_nanoseconds,
            "edit_to_test_milliseconds": self.edit_to_test_milliseconds,
            "tests": tests,
        })
    }

    /// Reads a store; unknown metrics and malformed entries are dropped.
    pub fn from_json(value: &Value) -> Option<BaselineStore> {
        let numbers = |value: &Value| -> Vec<u64> {
            value
                .as_array()
                .map(|items| items.iter().filter_map(Value::as_u64).collect())
                .unwrap_or_default()
        };
        let mut store = BaselineStore::new(value.get("machine")?.as_str()?);
        store.calibration_nanoseconds =
            numbers(value.get("calibration_nanoseconds").unwrap_or(&Value::Null));
        if let Some(scopes) = value
            .get("edit_to_test_milliseconds")
            .and_then(Value::as_object)
        {
            for (scope, history) in scopes {
                store
                    .edit_to_test_milliseconds
                    .insert(scope.clone(), numbers(history));
            }
        }
        for (id, samples) in value
            .get("tests")
            .and_then(Value::as_object)
            .into_iter()
            .flatten()
        {
            let mut baseline = TestBaseline::default();
            for metric in Metric::ALL {
                if let Some(values) = samples.get(metric.name()) {
                    baseline.samples.insert(metric.name(), numbers(values));
                }
            }
            store.tests.insert(id.clone(), baseline);
        }
        Some(store)
    }
}

fn push_bounded(values: &mut Vec<u64>, value: u64, limit: usize) {
    values.push(value);
    if values.len() > limit {
        let excess = values.len() - limit;
        values.drain(..excess);
    }
}

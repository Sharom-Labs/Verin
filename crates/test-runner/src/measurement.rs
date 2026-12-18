//! What the runner knows about one test: its identity, tier, and measured
//! costs.

use serde_json::Value;

/// A test's identity across runs: package, test target, and libtest name.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TestKey {
    pub package: String,
    pub target: String,
    pub name: String,
}

impl TestKey {
    pub fn new(package: &str, target: &str, name: &str) -> TestKey {
        TestKey {
            package: package.to_string(),
            target: target.to_string(),
            name: name.to_string(),
        }
    }

    /// `package/target::name`, the key in baselines and reports.
    pub fn id(&self) -> String {
        format!("{}/{}::{}", self.package, self.target, self.name)
    }
}

/// Which runs include a test. Regular tests run on every `just test` and
/// must stay under the time budget; slower tiers are opted into.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Tier {
    Regular,
    /// `#[ignore = "slow"]` or `#[ignore = "slow: why"]`.
    Slow,
}

impl Tier {
    pub fn name(self) -> &'static str {
        match self {
            Tier::Regular => "regular",
            Tier::Slow => "slow",
        }
    }

    /// The tier an ignored test belongs to, from its ignore reason; `None`
    /// means the test is disabled (for example "not implemented yet").
    pub fn of_ignored(reason: Option<&str>) -> Option<Tier> {
        let reason = reason?.trim();
        let word = reason.split([':', ' ', ',']).next().unwrap_or("");
        (word == "slow").then_some(Tier::Slow)
    }
}

/// The costs the runner compares against baselines. Wall time is
/// calibrated (divided by the measured contention factor), so baselines
/// describe a quiet machine.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Metrics {
    pub wall_nanoseconds: Option<u64>,
    pub instructions: Option<u64>,
    pub allocations: Option<u64>,
    pub allocated_bytes: Option<u64>,
    pub peak_heap_bytes: Option<u64>,
    pub engine_peak_bytes: Option<u64>,
}

/// One metric of [`Metrics`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Metric {
    WallNanoseconds,
    Instructions,
    Allocations,
    AllocatedBytes,
    PeakHeapBytes,
    EnginePeakBytes,
}

impl Metric {
    pub const ALL: [Metric; 6] = [
        Metric::WallNanoseconds,
        Metric::Instructions,
        Metric::Allocations,
        Metric::AllocatedBytes,
        Metric::PeakHeapBytes,
        Metric::EnginePeakBytes,
    ];

    /// Deterministic metrics: allocation and engine accounting.
    pub const MEMORY: [Metric; 4] = [
        Metric::Allocations,
        Metric::AllocatedBytes,
        Metric::PeakHeapBytes,
        Metric::EnginePeakBytes,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Metric::WallNanoseconds => "wall_nanoseconds",
            Metric::Instructions => "instructions",
            Metric::Allocations => "allocations",
            Metric::AllocatedBytes => "allocated_bytes",
            Metric::PeakHeapBytes => "peak_heap_bytes",
            Metric::EnginePeakBytes => "engine_peak_bytes",
        }
    }

    pub fn of(self, metrics: &Metrics) -> Option<u64> {
        match self {
            Metric::WallNanoseconds => metrics.wall_nanoseconds,
            Metric::Instructions => metrics.instructions,
            Metric::Allocations => metrics.allocations,
            Metric::AllocatedBytes => metrics.allocated_bytes,
            Metric::PeakHeapBytes => metrics.peak_heap_bytes,
            Metric::EnginePeakBytes => metrics.engine_peak_bytes,
        }
    }

    pub fn set(self, metrics: &mut Metrics, value: Option<u64>) {
        let slot = match self {
            Metric::WallNanoseconds => &mut metrics.wall_nanoseconds,
            Metric::Instructions => &mut metrics.instructions,
            Metric::Allocations => &mut metrics.allocations,
            Metric::AllocatedBytes => &mut metrics.allocated_bytes,
            Metric::PeakHeapBytes => &mut metrics.peak_heap_bytes,
            Metric::EnginePeakBytes => &mut metrics.engine_peak_bytes,
        };
        *slot = value;
    }
}

/// What a test's measurement guard (`verin_test_support::start`) wrote.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct GuardRecord {
    pub test: String,
    pub wall_nanoseconds: u64,
    pub instructions: Option<u64>,
    pub allocations: u64,
    pub allocated_bytes: u64,
    pub peak_heap_bytes: u64,
    pub engine_peak_bytes: Option<u64>,
    pub engine_leaked_bytes: Option<u64>,
    pub process_live_bytes: i64,
}

impl GuardRecord {
    /// Parses one line of a measurements file.
    pub fn parse(line: &str) -> Option<GuardRecord> {
        let value: Value = serde_json::from_str(line).ok()?;
        let number = |field: &str| value.get(field).and_then(Value::as_u64);
        Some(GuardRecord {
            test: value.get("test")?.as_str()?.to_string(),
            wall_nanoseconds: number("wall_nanoseconds")?,
            instructions: number("instructions"),
            allocations: number("allocations")?,
            allocated_bytes: number("allocated_bytes")?,
            peak_heap_bytes: number("peak_heap_bytes")?,
            engine_peak_bytes: number("engine_peak_bytes"),
            engine_leaked_bytes: number("engine_leaked_bytes"),
            process_live_bytes: value
                .get("process_live_bytes")
                .and_then(Value::as_i64)
                .unwrap_or(0),
        })
    }
}

/// One test's measured run, ready for classification.
#[derive(Clone, Debug, PartialEq)]
pub struct Observation {
    pub tier: Tier,
    /// Calibrated wall time and the guard's metrics.
    pub metrics: Metrics,
    /// Raw (uncalibrated) median wall time.
    pub raw_wall_nanoseconds: u64,
    /// The contention factor its wall time was divided by (at least 1).
    pub contention: f64,
    /// Engine bytes not returned by the end of the test.
    pub engine_leaked_bytes: Option<u64>,
    /// Whether the test used a measurement guard; without one only wall time
    /// (from the harness's progress output) is known.
    pub measured: bool,
}

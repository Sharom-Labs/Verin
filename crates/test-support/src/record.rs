use std::fs::OpenOptions;
use std::io::Write;

/// The environment variable naming the file the runner reads measurements
/// from (one JSON object per line). Unset under plain `cargo test`.
pub const MEASUREMENTS_VARIABLE: &str = "VERIN_TEST_MEASUREMENTS";

/// What one test cost, as measured between [`crate::start`] and its end.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Measurement {
    /// The libtest name of the test (its thread name).
    pub test: String,
    pub wall_nanoseconds: u64,
    /// Retired instructions of the process during the test, where readable.
    pub instructions: Option<u64>,
    pub allocations: u64,
    pub allocated_bytes: u64,
    /// The test thread's peak live heap bytes above its starting level.
    pub peak_heap_bytes: u64,
    /// Heap bytes allocated by the test thread and not freed by its end
    /// (informational: caches and memory freed on other threads skew it).
    pub retained_heap_bytes: i64,
    /// Peak engine-accounted bytes across tracked memories, if any.
    pub engine_peak_bytes: Option<u64>,
    /// Engine-accounted bytes not returned by the end, if any were tracked.
    pub engine_leaked_bytes: Option<u64>,
    /// Bytes live in the whole process when the test ended.
    pub process_live_bytes: i64,
    /// Whether the test was already failing when it ended.
    pub panicked: bool,
}

impl Measurement {
    /// One line of JSON, without a trailing newline.
    pub fn to_json_line(&self) -> String {
        format!(
            "{{\"test\":{},\"wall_nanoseconds\":{},\"instructions\":{},\"allocations\":{},\
             \"allocated_bytes\":{},\"peak_heap_bytes\":{},\"retained_heap_bytes\":{},\
             \"engine_peak_bytes\":{},\"engine_leaked_bytes\":{},\"process_live_bytes\":{},\
             \"panicked\":{}}}",
            json_string(&self.test),
            self.wall_nanoseconds,
            optional(self.instructions),
            self.allocations,
            self.allocated_bytes,
            self.peak_heap_bytes,
            self.retained_heap_bytes,
            optional(self.engine_peak_bytes),
            optional(self.engine_leaked_bytes),
            self.process_live_bytes,
            self.panicked,
        )
    }

    /// Appends this measurement to the runner's file, if the runner set one.
    pub(crate) fn append_to_runner_file(&self) {
        let Some(path) = std::env::var_os(MEASUREMENTS_VARIABLE) else {
            return;
        };
        let line = format!("{}\n", self.to_json_line());
        // One `write` per line on an append-mode file keeps lines whole even
        // if several tests in one process finish at once.
        let written = OpenOptions::new()
            .create(true)
            .append(true)
            .open(&path)
            .and_then(|mut file| file.write_all(line.as_bytes()));
        if let Err(error) = written {
            eprintln!(
                "verin-test-support: cannot append to {}: {error}",
                path.to_string_lossy()
            );
        }
    }
}

fn optional(value: Option<u64>) -> String {
    value.map_or_else(|| "null".to_string(), |v| v.to_string())
}

fn json_string(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

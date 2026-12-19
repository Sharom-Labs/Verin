//! Binding services outside mathematical dispatch.
type Choices = &'static [(&'static str, &'static str)];
#[derive(Clone, Copy)]
pub enum Setting {
    Digits,
    Bits,
    Seconds,
    Bytes,
    Threads,
    Flag,
    /// Rust type, shared choices in C numbering order, Python-only names.
    Choice(&'static str, Choices, Choices),
}
use Setting::*;
pub const SETTINGS: &[(&str, Setting)] = &[
    ("digits", Digits),
    ("bits", Bits),
    (
        "rounding",
        Choice(
            "Rounding",
            &[
                ("nearest", "Nearest"),
                ("toward_zero", "TowardZero"),
                ("toward_positive_infinity", "TowardPositiveInfinity"),
                ("toward_negative_infinity", "TowardNegativeInfinity"),
            ],
            &[],
        ),
    ),
    ("time_limit", Seconds),
    ("memory_limit", Bytes),
    ("memory_limit_engine", Bytes),
    ("threads", Threads),
    ("recording", Flag),
    (
        "minimum_evidence",
        Choice(
            "EvidenceLevel",
            &[
                ("lean_certified", "LeanCertified"),
                ("verin_proved", "VerinProved"),
                ("numerically_checked", "NumericallyChecked"),
            ],
            &[
                ("inconclusive", "Inconclusive"),
                ("unsupported", "Unsupported"),
                ("failed", "Failed"),
            ],
        ),
    ),
];

#[derive(Clone, Copy)]
pub enum Service {
    ErrorResume,
    Restart,
    Close,
    Read,
    Inspect,
    Value,
    Evaluate { documentation: &'static str },
    Save,
    Load,
}
use Service::*;
/// Approved context services (2026-12-18).
pub const SERVICES: &[(&str, Service)] = &[
    ("workspace_restart", Restart),
    ("context_settings", Read),
    (
        "evaluate",
        Evaluate {
            documentation: "Computes pending operations, continues stopped calls, releases holds, and finishes compact exact arithmetic.",
        },
    ),
    ("step", Inspect),
    ("step_close", Close),
    ("resume", Read),
    ("error_resume", ErrorResume),
    ("structure", Inspect),
    ("recorded_steps", Read),
    ("certificate", Inspect),
    ("certificate_fields", Value),
    ("save", Save),
    ("load_into", Load),
];

/// Approved accessors on an entered settings scope's recording.
pub const RECORDING_METHODS: &[(&str, &str, &str)] = &[
    (
        "trace",
        "_RecordedSteps",
        "Find the recorded steps that led to this result.",
    ),
    (
        "certificate",
        "_Certificate",
        "Read the certificate for this recorded result without checking it.",
    ),
    (
        "certify",
        "tuple[_Certificate, str]",
        "Return the certificate and the evidence level reached by checking it.",
    ),
];

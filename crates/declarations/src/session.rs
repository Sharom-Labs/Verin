//! Binding services outside mathematical dispatch. A proposal is generated
//! for the compiled C contract test only, never installed with the library.
#[derive(Clone, Copy)]
pub enum Setting {
    Digits,
    Bits,
    Seconds,
    Bytes,
    Threads,
    Flag,
    Choice(&'static str, &'static [(&'static str, &'static str)]),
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
    Evaluate,
    Save,
    Load,
}
use Service::*;
/// Context services: stable only once their C spelling and shape are approved.
pub const PROPOSALS: &[(&str, Service)] = &[
    ("workspace_restart", Restart),
    ("context_settings", Read),
    ("evaluate", Evaluate),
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

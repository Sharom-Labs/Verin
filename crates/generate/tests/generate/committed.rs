use cedar_generate::{Mode, default_root, generate, synchronize};

use crate::support::*;

/// The same check as `just generate --check`, so `cargo test` catches a
/// forgotten regeneration too.
#[test]
fn committed_output_matches_the_declarations() {
    let report = synchronize(&default_root(), &generate(&seed()).unwrap(), Mode::Check).unwrap();
    assert!(report.is_clean(), "run `just generate`: {report:#?}");
}

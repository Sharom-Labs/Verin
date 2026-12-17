use std::time::Duration;

use cedar_execution::{Interrupt, InterruptKind};

#[test]
fn messages_say_how_to_resume() {
    let time = Interrupt {
        kind: InterruptKind::TimeLimit {
            limit: Duration::from_secs(1),
            elapsed: Duration::from_secs(2),
        },
    };
    assert!(time.to_string().contains("larger time_limit"));
    let memory = Interrupt {
        kind: InterruptKind::MemoryLimit {
            limit: 10,
            measured: 20,
        },
    };
    assert!(memory.to_string().contains("larger memory_limit"));
    let engine = Interrupt {
        kind: InterruptKind::EngineMemoryLimit {
            limit: 10,
            measured: 20,
        },
    };
    assert!(engine.to_string().contains("larger memory_limit_engine"));
    assert_eq!(
        Interrupt {
            kind: InterruptKind::Cancelled
        }
        .to_string(),
        "cancelled"
    );
}

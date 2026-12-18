use verin_arithmetic::ArithmeticError;
use verin_execution::{Interrupt, InterruptKind};

#[test]
fn interrupts_convert_into_arithmetic_errors() {
    let interrupt = Interrupt {
        kind: InterruptKind::Cancelled,
    };
    let error: ArithmeticError = interrupt.clone().into();
    assert_eq!(error, ArithmeticError::Interrupted(interrupt));
}

#[test]
fn errors_display_their_cause() {
    assert_eq!(
        ArithmeticError::DivisionByZero.to_string(),
        "division by zero"
    );
    let cancelled = ArithmeticError::Interrupted(Interrupt {
        kind: InterruptKind::Cancelled,
    });
    assert_eq!(cancelled.to_string(), "cancelled");
}

use std::time::Duration;

use cedar_execution::{Clock, FakeClock};

#[test]
fn fake_clock_moves_only_when_advanced() {
    let fake = FakeClock::new();
    let clock = Clock::Fake(fake.clone());
    assert_eq!(clock.elapsed(), Duration::ZERO);
    fake.advance(Duration::from_millis(1500));
    fake.advance(Duration::from_millis(500));
    assert_eq!(clock.elapsed(), Duration::from_secs(2));
    assert_eq!(fake.elapsed(), Duration::from_secs(2));
}

#[test]
fn fake_clock_saturates_instead_of_overflowing_on_huge_steps() {
    let fake = FakeClock::new();
    fake.advance(Duration::MAX);
    fake.advance(Duration::MAX);
    assert!(fake.elapsed() >= Duration::from_secs(500 * 365 * 24 * 3600));
}

#[test]
fn system_clock_never_goes_backward() {
    let clock = Clock::system();
    let first = clock.elapsed();
    let second = clock.elapsed();
    assert!(second >= first);
}

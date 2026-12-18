//! Additional sampling for the oracle on macOS. The engine's portable
//! checkpoints enforce Linux RSS directly, but intentionally don't shell
//! out to `ps` on the hot path. Sample independently of those checkpoints.

use verin_execution::Run;

use crate::protocol::Failure;

#[cfg(not(target_os = "macos"))]
pub(crate) fn bounded<T>(
    run: &Run,
    _limit: u64,
    solve: impl FnOnce(&Run) -> Result<T, Failure>,
) -> Result<T, Failure> {
    solve(run)
}

#[cfg(target_os = "macos")]
pub(crate) fn bounded<T>(
    run: &Run,
    limit: u64,
    solve: impl FnOnce(&Run) -> Result<T, Failure>,
) -> Result<T, Failure> {
    use std::process::{Command, Stdio};
    use std::sync::mpsc::{self, RecvTimeoutError};
    use std::time::Duration;

    let (run, stop) = run.child();
    std::thread::scope(|scope| {
        let (done, receiver) = mpsc::channel::<()>();
        let watcher = scope.spawn(move || {
            let pid = std::process::id().to_string();
            while let Err(RecvTimeoutError::Timeout) =
                receiver.recv_timeout(Duration::from_millis(50))
            {
                let rss = Command::new("/bin/ps")
                    .args(["-o", "rss=", "-p", &pid])
                    .env("LC_ALL", "C")
                    .stderr(Stdio::null())
                    .output()
                    .ok()
                    .filter(|sample| sample.status.success())
                    .and_then(|sample| String::from_utf8(sample.stdout).ok())
                    .and_then(|sample| sample.trim().parse::<u64>().ok())
                    .and_then(|kib| kib.checked_mul(1024));
                let Some(rss) = rss else {
                    stop.cancel();
                    return Err(Failure::new(
                        "internal",
                        "could not sample oracle process RSS",
                    ));
                };
                if rss > limit {
                    stop.cancel();
                    return Err(Failure::new(
                        "resource_limit",
                        format!("memory limit of {limit} bytes reached (process uses {rss})"),
                    ));
                }
            }
            Ok(())
        });
        let result = solve(&run);
        drop(done);
        match watcher.join() {
            Ok(sampled) => sampled.and(result),
            Err(_) => Err(Failure::new("internal", "memory monitor failed")),
        }
    })
}

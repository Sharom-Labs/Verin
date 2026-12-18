//! Local Angreal v0 oracle. Only protocol messages go to stdout.
mod membership;
mod memory;
mod protocol;

use std::io::{self, BufRead, Read, Write};
use std::process::ExitCode;
use std::sync::mpsc::{self, Receiver};
use std::time::Duration;

use cedar_execution::CancelToken;
use serde_json::Value;

// The limit includes LF, on both sides of the connection.
const FRAME_LIMIT: usize = 1 << 20;
const DEFAULT_TIMEOUT: Duration = Duration::from_secs(8);
const DEFAULT_MEMORY_MIB: u64 = 512;
const MIB: u64 = 1 << 20;

/// The sole reader owns stdin and watches for EOF even while the solver runs.
fn frames(cancel: CancelToken) -> Receiver<io::Result<Vec<u8>>> {
    let (send, ready) = mpsc::sync_channel(1);
    std::thread::spawn(move || {
        let mut input = io::stdin().lock();
        loop {
            let mut frame = Vec::new();
            let mut reader = (&mut input).take((FRAME_LIMIT + 1) as u64);
            match reader.read_until(b'\n', &mut frame) {
                Ok(0) => break,
                Ok(_) => {
                    let last = frame.len() > FRAME_LIMIT || !frame.ends_with(b"\n");
                    // The client must wait for a reply before sending more
                    // frames. Do not block the EOF watcher or buffer a backlog.
                    if send.try_send(Ok(frame)).is_err() {
                        break;
                    }
                    if last {
                        return;
                    }
                }
                Err(error) => {
                    let _ = send.try_send(Err(error));
                    return;
                }
            }
        }
        cancel.cancel();
        drop(send);
        // A well-behaved solver sees cancellation at its next checkpoint.
        // Also exit if its stdout write is blocked by a departed client.
        std::thread::sleep(Duration::from_millis(250));
        std::process::exit(0);
    });
    ready
}

#[derive(Default)]
struct Frame(Vec<u8>);

impl Write for Frame {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if bytes.len() >= FRAME_LIMIT - self.0.len() {
            return Err(io::Error::other("response exceeds 1 MiB"));
        }
        self.0.extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn send_reply(output: &mut impl Write, reply: &Value, keep_open: bool) -> io::Result<bool> {
    let mut frame = Frame::default();
    let keep_open = if serde_json::to_writer(&mut frame, reply).is_ok() {
        keep_open
    } else {
        frame.0.clear();
        let bounded = protocol::oversized_reply(reply, true);
        if serde_json::to_writer(&mut frame, &bounded).is_ok() {
            keep_open
        } else {
            // An echo alone may be too large. Send an uncorrelated diagnostic
            // and close rather than emitting a partial or oversized frame.
            frame.0.clear();
            serde_json::to_writer(&mut frame, &protocol::oversized_reply(reply, false))?;
            false
        }
    };
    frame.0.push(b'\n');
    output.write_all(&frame.0)?;
    output.flush()?;
    Ok(keep_open)
}

fn session(mut output: impl Write, timeout: Duration, memory_limit: u64) -> io::Result<()> {
    let cancel = CancelToken::new();
    let input = frames(cancel.clone());
    let mut state = protocol::Session::new(timeout, memory_limit, cancel.clone());
    for frame in input {
        let frame = frame?;
        if cancel.is_cancelled() {
            break;
        }
        let (reply, keep_open) = if frame.len() > FRAME_LIMIT {
            (
                state.frame_error("resource_limit", "frame exceeds 1 MiB"),
                false,
            )
        } else if !frame.ends_with(b"\n") {
            (
                state.frame_error("invalid_input", "frame must end in LF"),
                false,
            )
        } else {
            match serde_json::from_slice::<Value>(&frame) {
                Ok(message) => state.exchange(&message),
                Err(_) => (
                    state.frame_error("invalid_input", "expected one UTF-8 JSON object"),
                    false,
                ),
            }
        };
        if cancel.is_cancelled() || !send_reply(&mut output, &reply, keep_open)? {
            break;
        }
    }
    Ok(())
}

fn options() -> Option<(Duration, u64)> {
    let mut args = std::env::args_os().skip(1);
    let mut timeout = None;
    let mut memory = None;
    while let Some(flag) = args.next() {
        let value = args.next()?.to_str()?.parse::<u64>().ok()?;
        match flag.to_str()? {
            "--timeout-ms" if timeout.is_none() => timeout = Some(Duration::from_millis(value)),
            "--memory-mib" if memory.is_none() && value > 0 => {
                memory = Some(value.checked_mul(MIB)?)
            }
            _ => return None,
        }
    }
    Some((
        timeout.unwrap_or(DEFAULT_TIMEOUT),
        memory.unwrap_or(DEFAULT_MEMORY_MIB * MIB),
    ))
}

fn main() -> ExitCode {
    match options() {
        Some((timeout, memory_limit)) => {
            match session(io::stdout().lock(), timeout, memory_limit) {
                Ok(()) => ExitCode::SUCCESS,
                Err(error) if error.kind() == io::ErrorKind::BrokenPipe => ExitCode::SUCCESS,
                Err(error) => {
                    eprintln!("verin-oracle: {error}");
                    ExitCode::FAILURE
                }
            }
        }
        None => {
            eprintln!(
                "Usage: verin-oracle [--timeout-ms MILLISECONDS] [--memory-mib POSITIVE_MIB]"
            );
            ExitCode::FAILURE
        }
    }
}

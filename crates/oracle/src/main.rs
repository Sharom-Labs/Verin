//! Local Angreal v0 oracle. Only protocol messages go to stdout.
mod membership;
mod protocol;

use std::io::{self, BufRead, Read, Write};
use std::process::ExitCode;
use std::time::Duration;

use serde_json::Value;

// Do not buffer an unbounded line, even if the sender never supplies LF.
const FRAME_LIMIT: usize = 1 << 20;

fn session(mut input: impl BufRead, mut output: impl Write, timeout: Duration) -> io::Result<()> {
    let mut state = protocol::Session::new(timeout);
    let mut frame = Vec::new();
    loop {
        frame.clear();
        let mut reader = (&mut input).take((FRAME_LIMIT + 1) as u64);
        if reader.read_until(b'\n', &mut frame)? == 0 {
            return Ok(());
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
        serde_json::to_writer(&mut output, &reply)?;
        output.write_all(b"\n")?;
        output.flush()?;
        if !keep_open {
            return Ok(());
        }
    }
}

fn main() -> ExitCode {
    let mut args = std::env::args_os().skip(1);
    let timeout = match args.next() {
        None => Some(Duration::from_secs(10)),
        Some(flag) if flag == "--timeout-ms" => args
            .next()
            .and_then(|arg| arg.to_str()?.parse::<u64>().ok())
            .map(Duration::from_millis),
        _ => None,
    };
    match timeout.filter(|_| args.next().is_none()) {
        Some(timeout) => match session(io::stdin().lock(), io::stdout().lock(), timeout) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("verin-oracle: {error}");
                ExitCode::FAILURE
            }
        },
        None => {
            eprintln!("Usage: verin-oracle [--timeout-ms MILLISECONDS]");
            ExitCode::FAILURE
        }
    }
}

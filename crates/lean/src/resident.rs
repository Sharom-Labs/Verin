//! Checking claims through Angreal's resident checker, `angreal-check`.
//!
//! A fresh Lean process pays for importing Mathlib on every run (seconds,
//! and about 3 GB). The resident checker imports a header's modules once
//! and then checks file after file against that loaded environment, each
//! from a fresh copy of it, so one check never sees another's declarations.
//! It speaks JSON lines: one request per line on its standard input, one
//! response per line on its standard output.
//!
//! Each claim is one request: a file holding only that claim, with
//! `expect` naming its theorem and the statement it must prove. A claim is
//! accepted only when the checker says `ok`, which requires no error, the
//! kernel's replay of everything the file added, only the standard axioms,
//! and the named theorem proving the expected statement (by the kernel's
//! definitional equality, with the statement elaborated without the file);
//! Verin checks the response's declarations and axioms again itself.
//!
//! A time limit, a crash, or an answer that is not a verdict leaves the
//! claim not checked: rejected for now, and never stored in the cache.
//!
//! The checker is started lazily, reused for every check in the process,
//! started again after it exits, and stopped after two hours without a
//! request (it holds its imports' memory) or when the process ends (its
//! standard input closes).

use std::ffi::OsString;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
use std::sync::{Arc, Mutex, Once};
use std::time::{Duration, Instant};

use serde_json::Value;

use crate::LeanError;
use crate::claims::{LeanClaim, Verdict};
use crate::output::STANDARD_AXIOMS;
use crate::project::LeanProject;
use crate::run::{OPENS, TIME_LIMIT, claims_file};

/// Names the `angreal-check` executable; without it, `angreal-check` is
/// looked up on `PATH`. The same variable as OSR's resident `check-file`.
pub const CHECKER_VARIABLE: &str = "ANGREAL_CHECK";

/// How long the shared checker may sit unused before it is stopped.
const IDLE: Duration = Duration::from_secs(2 * 60 * 60);

/// How long a new checker may wait for the machine to have room for it
/// (`one-lean --admit-only`) before its first answer is due.
const ADMISSION: Duration = Duration::from_secs(60 * 60);

/// How much of the checker's standard error to keep, for messages.
const STDERR_TAIL: usize = 4096;

/// The resident checker to use: the executable named by `ANGREAL_CHECK`,
/// else `angreal-check` on `PATH`, else `None` (claims are checked in fresh
/// Lean processes). An error when `ANGREAL_CHECK` names nothing runnable.
pub fn checker() -> Result<Option<PathBuf>, LeanError> {
    if let Some(named) = std::env::var_os(CHECKER_VARIABLE).filter(|value| !value.is_empty()) {
        let path = PathBuf::from(&named);
        return if path.is_file() {
            Ok(Some(path))
        } else {
            Err(LeanError(format!(
                "{CHECKER_VARIABLE} names {}, which is not a file; unset it to check claims \
                 in fresh Lean processes",
                path.display()
            )))
        };
    }
    Ok(on_path("angreal-check"))
}

/// `name` in a folder of `PATH`, if it is there.
fn on_path(name: &str) -> Option<PathBuf> {
    std::env::split_paths(&std::env::var_os("PATH")?)
        .map(|folder| folder.join(name))
        .find(|path| path.is_file())
}

/// Limits of a [`ResidentChecker`]; [`Limits::default`] is what Verin uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// The longest one request may take, an import included; the checker
    /// enforces it.
    pub request: Duration,
    /// How much longer than `request` Verin waits for an answer before it
    /// gives up on the checker.
    pub grace: Duration,
    /// Extra time for the first answer of a newly started checker, which may
    /// wait for memory before it starts.
    pub admission: Duration,
    /// How long the checker may sit unused before it is stopped.
    pub idle: Duration,
}

impl Default for Limits {
    fn default() -> Limits {
        Limits {
            request: TIME_LIMIT,
            grace: Duration::from_secs(60),
            admission: ADMISSION,
            idle: IDLE,
        }
    }
}

/// One `angreal-check` process, started when first needed and again after
/// it exits, for one Lean project at a time.
pub struct ResidentChecker {
    command: Vec<OsString>,
    fingerprint: String,
    limits: Limits,
    process: Option<Process>,
    last_used: Instant,
    imports: usize,
    starts: usize,
}

/// A running checker.
struct Process {
    /// The project root and module path it was started with.
    project: (PathBuf, OsString),
    child: Child,
    stdin: ChildStdin,
    lines: Receiver<String>,
    stderr: Arc<Mutex<String>>,
    next_id: u64,
    answered: bool,
}

/// What a response says about one claim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Judgement {
    /// Proved, by the checker's verdict and Verin's reading of it.
    Accepted,
    /// Lean rejected it; final, and stored in the cache.
    Rejected(String),
    /// No verdict on the claim (a time limit, a crash, an answer that is not
    /// a verdict); not stored.
    NotChecked(String),
    /// An error outside the claim, in the imports or setup: nothing in this
    /// project can be checked.
    Setup(String),
}

impl ResidentChecker {
    /// The checker at `checker`, started through `one-lean --admit-only`
    /// when `one-lean` is on `PATH` (it waits until the machine has memory
    /// and an idle core, then runs the checker without holding a build
    /// slot).
    pub fn new(checker: &Path) -> ResidentChecker {
        let mut command = Vec::new();
        if let Some(one_lean) = on_path("one-lean") {
            command.push(one_lean.into_os_string());
            command.push("--admit-only".into());
        }
        command.push(checker.as_os_str().to_owned());
        ResidentChecker::with_command(command, checker, Limits::default())
    }

    /// A checker run as `command` (its program and arguments), identified in
    /// the verdict cache by `checker`'s path, size, and modification time.
    pub fn with_command(command: Vec<OsString>, checker: &Path, limits: Limits) -> ResidentChecker {
        let stamp = std::fs::metadata(checker)
            .ok()
            .map_or(String::new(), |metadata| {
                let modified = metadata
                    .modified()
                    .ok()
                    .and_then(|time| time.duration_since(std::time::UNIX_EPOCH).ok())
                    .map_or(0, |time| time.as_nanos());
                format!(" {} {modified}", metadata.len())
            });
        ResidentChecker {
            command,
            fingerprint: format!("resident {}{stamp}", checker.display()),
            limits,
            process: None,
            last_used: Instant::now(),
            imports: 0,
            starts: 0,
        }
    }

    /// Identifies the checking path in the verdict cache.
    pub fn fingerprint(&self) -> &str {
        &self.fingerprint
    }

    /// Imports the checker reported making (each costs seconds).
    pub fn imports(&self) -> usize {
        self.imports
    }

    /// Checker processes started.
    pub fn starts(&self) -> usize {
        self.starts
    }

    /// Whether a checker process is running.
    pub fn is_running(&mut self) -> bool {
        self.process
            .as_mut()
            .is_some_and(|process| matches!(process.child.try_wait(), Ok(None)))
    }

    /// Stops the checker if it has been unused for longer than the idle
    /// limit; whether it stopped one.
    pub fn stop_if_idle(&mut self) -> bool {
        if self.process.is_some() && self.last_used.elapsed() > self.limits.idle {
            self.stop();
            true
        } else {
            false
        }
    }

    /// Stops the checker: closes its input, so it stops its worker and
    /// exits, and kills it if it has not after a few seconds.
    pub fn stop(&mut self) {
        self.stop_within(Duration::from_secs(5));
    }

    /// Stops the checker, killing it if it has not exited `patience` after
    /// its input closed.
    fn stop_within(&mut self, patience: Duration) {
        if let Some(process) = self.process.take() {
            let Process {
                mut child, stdin, ..
            } = process;
            drop(stdin);
            let deadline = Instant::now() + patience;
            while matches!(child.try_wait(), Ok(None)) && Instant::now() < deadline {
                std::thread::sleep(Duration::from_millis(10));
            }
            let _ = child.kill();
            let _ = child.wait();
        }
    }

    /// Checks one claim; the verdict, and whether it is final (and goes in
    /// the cache). An error only for a problem outside the claim.
    pub(crate) fn check_claim(
        &mut self,
        project: &LeanProject,
        claim: &LeanClaim,
    ) -> Result<(Verdict, bool), LeanError> {
        let (text, ranges, names) = claims_file(&[claim], false);
        let Some(expected) = expected_type(&claim.statement) else {
            let reason = "not checked: the statement could not be split into binders and a \
                          proposition for the checker";
            return Ok((Verdict::Rejected(reason.into()), false));
        };
        let judgement = self.check_text(project, &text, &names[0], &expected, ranges[0]);
        Ok(match judgement {
            Judgement::Accepted => (Verdict::Accepted, true),
            Judgement::Rejected(reason) => (Verdict::Rejected(reason), true),
            Judgement::NotChecked(reason) => {
                (Verdict::Rejected(format!("not checked: {reason}")), false)
            }
            Judgement::Setup(reason) => return Err(LeanError(reason)),
        })
    }

    /// Checks the Lean file `text`, which must add the theorem `name` proving
    /// `expected` within `lines` (1-based, inclusive). Public for tests of
    /// what the checker accepts; [`check_resident`](crate::check_resident)
    /// is what uses it.
    pub fn check_text(
        &mut self,
        project: &LeanProject,
        text: &str,
        name: &str,
        expected: &str,
        lines: (usize, usize),
    ) -> Judgement {
        let request = serde_json::json!({
            "text": text,
            "path": "VerinClaim.lean",
            "timeout_ms": self.limits.request.as_millis() as u64,
            "expect": [{"name": name, "type": expected}],
        });
        match self.request(project, request) {
            Ok(response) => {
                if response.get("import_ms").is_some() {
                    self.imports += 1;
                }
                judge(&response, name, lines)
            }
            Err(reason) => Judgement::NotChecked(reason),
        }
    }

    /// Sends `request` (an object; its `id` is set here) and returns the
    /// response, starting the checker if needed. An error when there is no
    /// response: the checker is stopped, and the next request starts it
    /// again.
    fn request(&mut self, project: &LeanProject, mut request: Value) -> Result<Value, String> {
        if self.process.is_some()
            && (self.last_used.elapsed() > self.limits.idle || !self.is_running())
        {
            self.stop();
        }
        let key = (project.root.clone(), project.lean_path.clone());
        if self
            .process
            .as_ref()
            .is_some_and(|process| process.project != key)
        {
            self.stop();
        }
        if self.process.is_none() {
            self.process = Some(self.start(project)?);
            self.starts += 1;
        }
        self.last_used = Instant::now();
        let limits = self.limits;
        let process = self.process.as_mut().expect("started above");
        let id = process.next_id.to_string();
        process.next_id += 1;
        request["id"] = Value::String(id.clone());
        let mut line = request.to_string();
        line.push('\n');
        let mut wait = limits.request + limits.grace;
        if !process.answered {
            wait += limits.admission;
        }
        let sent = process
            .stdin
            .write_all(line.as_bytes())
            .and_then(|()| process.stdin.flush());
        let outcome = match sent {
            Err(error) => Err(format!("could not write to the checker: {error}")),
            Ok(()) => match process.lines.recv_timeout(wait) {
                Ok(answer) => match serde_json::from_str::<Value>(&answer) {
                    Ok(response) if response.get("id") == Some(&Value::String(id)) => {
                        process.answered = true;
                        Ok(response)
                    }
                    Ok(_) => Err("the checker answered another request".into()),
                    Err(error) => Err(format!("the checker's answer is not JSON: {error}")),
                },
                Err(RecvTimeoutError::Timeout) => Err(format!(
                    "the checker did not answer within {} ms",
                    wait.as_millis()
                )),
                Err(RecvTimeoutError::Disconnected) => {
                    let _ = process.child.wait();
                    let tail = process.stderr.lock().map(|t| t.clone()).unwrap_or_default();
                    Err(format!("the checker exited without answering:\n{tail}"))
                }
            },
        };
        self.last_used = Instant::now();
        if outcome.is_err() {
            // It failed or stopped answering: no point waiting for it.
            self.stop_within(Duration::ZERO);
        }
        outcome
    }

    fn start(&self, project: &LeanProject) -> Result<Process, String> {
        let (program, arguments) = self.command.split_first().ok_or("no checker command")?;
        let mut child = Command::new(program)
            .args(arguments)
            .env("LEAN_PATH", &project.lean_path)
            .current_dir(&project.root)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|error| format!("could not start the checker: {error}"))?;
        let stdin = child.stdin.take().ok_or("the checker has no input")?;
        let stdout = child.stdout.take().ok_or("the checker has no output")?;
        let (sender, lines) = mpsc::channel();
        std::thread::spawn(move || {
            for line in BufReader::new(stdout).lines() {
                let Ok(line) = line else { break };
                if !line.trim().is_empty() && sender.send(line).is_err() {
                    break;
                }
            }
        });
        let stderr = Arc::new(Mutex::new(String::new()));
        if let Some(mut pipe) = child.stderr.take() {
            let tail = Arc::clone(&stderr);
            std::thread::spawn(move || {
                let mut buffer = [0u8; 4096];
                while let Ok(read) = pipe.read(&mut buffer) {
                    if read == 0 {
                        break;
                    }
                    if let Ok(mut tail) = tail.lock() {
                        tail.push_str(&String::from_utf8_lossy(&buffer[..read]));
                        if tail.len() > STDERR_TAIL {
                            let mut cut = tail.len() - STDERR_TAIL;
                            while !tail.is_char_boundary(cut) {
                                cut += 1;
                            }
                            tail.drain(..cut);
                        }
                    }
                }
            });
        }
        Ok(Process {
            project: (project.root.clone(), project.lean_path.clone()),
            child,
            stdin,
            lines,
            stderr,
            next_id: 1,
            answered: false,
        })
    }
}

impl Drop for ResidentChecker {
    fn drop(&mut self) {
        self.stop();
    }
}

/// The checker shared by every check in this process.
static SHARED: Mutex<Option<ResidentChecker>> = Mutex::new(None);

/// Runs `body` with the shared checker for `checker`, creating it (or
/// replacing one for another executable) first. The first use also starts
/// a thread that stops the shared checker once it has sat idle too long.
pub(crate) fn with_shared<T>(
    checker: &Path,
    body: impl FnOnce(&mut ResidentChecker) -> Result<T, LeanError>,
) -> Result<T, LeanError> {
    static REAPER: Once = Once::new();
    REAPER.call_once(|| {
        std::thread::spawn(|| {
            loop {
                std::thread::sleep(Duration::from_secs(60));
                if let Ok(mut shared) = SHARED.lock()
                    && let Some(resident) = shared.as_mut()
                {
                    resident.stop_if_idle();
                }
            }
        });
    });
    let mut shared = SHARED
        .lock()
        .map_err(|_| LeanError("the resident checker's lock is poisoned".into()))?;
    let wanted = ResidentChecker::new(checker);
    // A rebuilt checker at the same path must not answer under the old
    // one's identity when its process is started again.
    if shared.as_ref().is_none_or(|current| {
        current.command != wanted.command || current.fingerprint != wanted.fingerprint
    }) {
        *shared = Some(wanted);
    }
    body(shared.as_mut().expect("set above"))
}

/// Stops the shared checker, if one is running; the next check starts it
/// again. Without this, it stops after two idle hours or with the process.
pub fn stop_resident_checker() {
    if let Ok(mut shared) = SHARED.lock()
        && let Some(resident) = shared.as_mut()
    {
        resident.stop();
    }
}

/// The type a claim's theorem must have, as Lean source elaborated without
/// the claim's file: `open scoped … in ∀ <binders>, <proposition>`. The
/// statement is split at its first colon outside brackets; `None` when
/// there is none or the statement holds something the split does not
/// understand (a string or a comment).
pub fn expected_type(statement: &str) -> Option<String> {
    if statement.contains('"') || statement.contains("--") || statement.contains("/-") {
        return None;
    }
    let mut depth = 0usize;
    let mut split = None;
    let mut characters = statement.char_indices().peekable();
    while let Some((at, character)) = characters.next() {
        match character {
            '(' | '[' | '{' | '⦃' | '⟨' | '«' => depth += 1,
            ')' | ']' | '}' | '⦄' | '⟩' | '»' => depth = depth.checked_sub(1)?,
            ':' if depth == 0 => {
                if matches!(characters.peek(), Some((_, ':' | '='))) {
                    characters.next();
                    continue;
                }
                split = Some(at);
                break;
            }
            _ => {}
        }
    }
    let at = split?;
    let binders = statement[..at].trim();
    let proposition = statement[at + 1..].trim();
    if proposition.is_empty() {
        return None;
    }
    Some(if binders.is_empty() {
        format!("{OPENS} in {proposition}")
    } else {
        format!("{OPENS} in ∀ {binders}, {proposition}")
    })
}

/// What `response` says about the theorem `name` of a file whose claim
/// spans `lines`. Accepted only when the checker said `ok` with no failure
/// and no error, and its declarations hold `name` exactly once, as a
/// theorem, with every declaration using only the standard axioms. Public
/// so tests can check it on forged responses.
pub fn judge(response: &Value, name: &str, lines: (usize, usize)) -> Judgement {
    let text = |value: &Value| value.as_str().map(str::to_string);
    let failures: Vec<String> = response
        .get("failures")
        .and_then(Value::as_array)
        .map(|list| {
            list.iter()
                .map(|f| text(f).unwrap_or_else(|| f.to_string()))
                .collect()
        })
        .unwrap_or_default();
    let Some(ok) = response.get("ok").and_then(Value::as_bool) else {
        return Judgement::NotChecked(format!("the checker's answer has no verdict: {response}"));
    };
    // Only the worker's verdicts carry messages; the supervisor's own
    // failures (a time limit, a crashed worker) and refusals to check (an
    // imported file rebuilt) do not.
    let Some(messages) = response.get("messages").and_then(Value::as_array) else {
        return Judgement::NotChecked(if failures.is_empty() {
            "the checker gave no messages".into()
        } else {
            failures.join("\n")
        });
    };
    if response.get("reload").is_some() {
        return Judgement::NotChecked(failures.join("\n"));
    }
    let mut errors = String::new();
    let mut outside = String::new();
    for message in messages {
        if message.get("severity").and_then(Value::as_str) != Some("error") {
            continue;
        }
        let line = message.get("line").and_then(Value::as_u64);
        let shown = format!(
            "{}:{}: error: {}\n",
            line.unwrap_or(0),
            message.get("column").and_then(Value::as_u64).unwrap_or(0),
            message.get("text").and_then(text).unwrap_or_default()
        );
        let inside = line.is_some_and(|line| (lines.0..=lines.1).contains(&(line as usize)));
        if inside {
            errors.push_str(&shown);
        } else {
            outside.push_str(&shown);
        }
    }
    if !outside.is_empty() {
        return Judgement::Setup(format!(
            "Lean reported an error outside the claims (imports or setup):\n{outside}"
        ));
    }
    let declarations = response
        .get("declarations")
        .and_then(Value::as_array)
        .map(Vec::as_slice)
        .unwrap_or_default();
    if !ok {
        let mut reason = errors;
        for failure in failures.iter().filter(|f| *f != "Lean reported errors") {
            reason.push_str(failure);
            reason.push('\n');
        }
        if reason.is_empty() {
            return Judgement::NotChecked("the checker rejected the file without a reason".into());
        }
        return Judgement::Rejected(reason);
    }
    // `ok`: check what it rests on again.
    let standard = |declaration: &Value| {
        declaration
            .get("axioms")
            .and_then(Value::as_array)
            .is_some_and(|axioms| {
                axioms
                    .iter()
                    .all(|axiom| axiom.as_str().is_some_and(|a| STANDARD_AXIOMS.contains(&a)))
            })
    };
    let named: Vec<&Value> = declarations
        .iter()
        .filter(|d| d.get("name").and_then(Value::as_str) == Some(name))
        .collect();
    let problem = if !failures.is_empty() || !errors.is_empty() {
        Some("it reported failures or errors")
    } else if named.len() != 1 {
        Some("it did not list the theorem exactly once")
    } else if named[0].get("kind").and_then(Value::as_str) != Some("theorem") {
        Some("the declaration is not a theorem")
    } else if !declarations.iter().all(standard) {
        Some("a declaration does not use only the standard axioms")
    } else {
        None
    };
    match problem {
        None => Judgement::Accepted,
        Some(problem) => {
            Judgement::NotChecked(format!("the checker said ok, but {problem}: {response}"))
        }
    }
}

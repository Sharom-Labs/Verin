use std::time::Duration;

use verin_execution::{CancelToken, Clock, EngineMemory, Limits, Run};
use serde_json::{Value, json};

use crate::{membership, memory};

const PROTOCOL: &str = "angreal/0";
const MEMBERSHIP: &str = "ideal_membership";
// Bump when certificate encoding or answers change, including engine changes.
const VERSION: &str = concat!("2+verin-", env!("CARGO_PKG_VERSION"));

pub(crate) struct Session {
    ready: bool,
    timeout: Duration,
    memory_limit: u64,
    cancel: CancelToken,
}

impl Session {
    pub(crate) fn new(timeout: Duration, memory_limit: u64, cancel: CancelToken) -> Self {
        Self {
            ready: false,
            timeout,
            memory_limit,
            cancel,
        }
    }

    pub(crate) fn frame_error(&self, code: &'static str, message: &str) -> Value {
        // With no parseable envelope, neither the ID nor the kind is known.
        Failure::new(code, message).reply(!self.ready, "", "")
    }

    /// Return one reply, and whether the client can continue this session.
    pub(crate) fn exchange(&mut self, message: &Value) -> (Value, bool) {
        let message_type = message["type"].as_str();
        let hello_error = match message_type {
            Some("hello") => true,
            Some("request") => false,
            _ => !self.ready,
        };
        let id = message["id"].as_str().unwrap_or_default();
        let kind = message["kind"].as_str().unwrap_or_default();
        let bad_envelope = |reason| (Failure::invalid(reason).reply(hello_error, id, kind), false);
        if message["protocol"].as_str() != Some(PROTOCOL) {
            return (
                Failure::invalid("expected protocol angreal/0").reply(hello_error, "", ""),
                false,
            );
        }
        if !message["id"].is_string() {
            return bad_envelope("expected a string id");
        }
        match message_type {
            Some("hello") if !self.ready => {
                self.ready = true;
                (
                    json!({"protocol": PROTOCOL, "type": "hello_result", "id": id,
                    "oracle": {"name": "verin", "version": VERSION, "capabilities": [MEMBERSHIP]}}),
                    true,
                )
            }
            Some("request") if self.ready && message["kind"].is_string() => {
                if kind != MEMBERSHIP {
                    return (
                        Failure::new("unsupported", "unsupported certificate kind")
                            .reply(false, id, kind),
                        true,
                    );
                }
                let run = Run::new(
                    Limits {
                        time_limit: Some(self.timeout),
                        memory_limit: Some(self.memory_limit),
                        ..Limits::default()
                    },
                    Clock::system(),
                    self.cancel.clone(),
                    EngineMemory::new(),
                    1,
                );
                let result = match memory::bounded(&run, self.memory_limit, |run| {
                    membership::solve(&message["input"], run)
                }) {
                    Ok(Some(cofactors)) => {
                        json!({"protocol": PROTOCOL, "type": "response", "id": id,
                        "kind": kind, "status": "ok", "certificate": {"cofactors": cofactors}})
                    }
                    Ok(None) => json!({"protocol": PROTOCOL, "type": "response", "id": id,
                        "kind": kind, "status": "not_found"}),
                    Err(error) => error.reply(false, id, kind),
                };
                (result, true)
            }
            _ => bad_envelope("expected hello first, then requests with a string kind"),
        }
    }
}

pub(crate) fn oversized_reply(reply: &Value, correlate: bool) -> Value {
    let echo = |field: &str| {
        if correlate {
            reply[field].as_str().unwrap_or_default()
        } else {
            ""
        }
    };
    Failure::new("resource_limit", "response exceeds 1 MiB").reply(
        reply["type"] == "hello_result",
        echo("id"),
        echo("kind"),
    )
}

pub(crate) struct Failure {
    code: &'static str,
    message: String,
}

impl Failure {
    pub(crate) fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }

    pub(crate) fn invalid(message: &str) -> Self {
        Self::new("invalid_input", message)
    }

    fn reply(self, hello: bool, id: &str, kind: &str) -> Value {
        let error = json!({"code": self.code, "message": self.message});
        if hello {
            json!({"protocol": PROTOCOL, "type": "hello_result", "id": id, "error": error})
        } else {
            json!({"protocol": PROTOCOL, "type": "response", "id": id, "kind": kind, "status": "error", "error": error})
        }
    }
}

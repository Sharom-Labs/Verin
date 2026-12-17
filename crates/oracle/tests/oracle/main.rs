use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
use std::time::Duration;

use cedar_arithmetic::{Integer, Rational};
use cedar_execution::Run;
use serde_json::{Value, json};

const WAIT: Duration = Duration::from_secs(5);
const KIND: &str = "ideal_membership";

struct Client {
    child: Child,
    input: Option<ChildStdin>,
    output: Receiver<String>,
}

impl Client {
    fn spawn(args: &[&str]) -> Self {
        let mut child = Command::new(env!("CARGO_BIN_EXE_verin-oracle"))
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let input = child.stdin.take();
        let out = child.stdout.take().unwrap();
        let (send, output) = mpsc::channel();
        std::thread::spawn(move || {
            for line in BufReader::new(out).lines() {
                if send.send(line.expect("valid UTF-8 from oracle")).is_err() {
                    break;
                }
            }
        });
        Self {
            child,
            input,
            output,
        }
    }

    fn send(&mut self, raw: &[u8]) {
        let input = self.input.as_mut().unwrap();
        input.write_all(raw).unwrap();
        input.flush().unwrap();
    }

    fn receive(&self) -> Value {
        let line = self.output.recv_timeout(WAIT).expect("one prompt response");
        assert!(
            line.starts_with('{'),
            "stdout must start with a JSON object: {line:?}"
        );
        serde_json::from_str(&line).unwrap()
    }

    fn exchange(&mut self, message: Value) -> Value {
        self.send(format!("{message}\n").as_bytes());
        let reply = self.receive();
        assert_eq!(reply["protocol"], "angreal/0");
        assert_eq!(reply["id"], message["id"]);
        reply
    }

    fn hello(&mut self) {
        let hello = self.exchange(json!({"protocol":"angreal/0", "type":"hello", "id":"ready"}));
        assert_eq!(hello["type"], "hello_result");
        assert_eq!(hello["oracle"]["capabilities"], json!([KIND]));
        assert!(!hello["oracle"]["version"].as_str().unwrap().is_empty());
        assert!(!hello["oracle"]["name"].as_str().unwrap().is_empty());
    }

    fn request(&mut self, id: &str, input: Value) -> Value {
        let reply = self.exchange(request(id, input));
        assert_eq!(reply["type"], "response");
        assert_eq!(reply["kind"], KIND);
        reply
    }

    fn close(mut self) {
        self.input.take();
        assert_eq!(
            self.output.recv_timeout(WAIT),
            Err(RecvTimeoutError::Disconnected)
        );
        assert!(self.child.wait().unwrap().success());
    }
}

impl Drop for Client {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn request(id: &str, input: Value) -> Value {
    json!({"protocol":"angreal/0", "type":"request", "id":id, "kind":KIND, "input":input})
}

fn error(reply: Value, code: &str) {
    assert_eq!(reply["status"], "error", "{reply}");
    assert_eq!(reply["error"]["code"], code, "{reply}");
    assert!(reply.get("certificate").is_none());
}

#[test]
#[ignore = "slow: starts and talks to an oracle process"]
fn one_session_proposes_exact_certificates_and_reports_not_found() {
    let mut client = Client::spawn(&[]);
    client.hello();
    // S-polynomial x - y² from x² - y and xy - 1, multiplied by 1 + x² + y.
    // Scale both generators and put a zero between them: wire cofactors
    // must be in hypothesis order, not Gröbner basis order.
    let input = json!({"variables":2, "hypotheses":[
        [["1234567890123456789012345678901",[[0,2]]], ["-1234567890123456789012345678901",[[1,1]]]],
        [], [["-2/3",[]],["2/3",[[0,1],[1,1]]]]
    ], "goal":[["1",[[0,1]]],["1",[[0,1],[1,1]]],["-1",[[0,2],[1,2]]],
                  ["1",[[0,3]]],["-1",[[1,2]]],["-1",[[1,3]]]]});
    let reply = client.request("proof/α", input.clone());
    assert_eq!(reply["status"], "ok", "{reply}");
    let cofactors = reply["certificate"]["cofactors"].as_array().unwrap();
    let hypotheses = input["hypotheses"].as_array().unwrap();
    assert_eq!(cofactors.len(), hypotheses.len());
    assert_eq!(cofactors[1], json!([]));
    assert_eq!(
        multiply_back(cofactors, hypotheses, 2),
        polynomial(&input["goal"], 2)
    );

    let reply = client.request(
        "not-in-ideal",
        json!({"variables":2,"hypotheses":hypotheses,"goal":[["1",[]]]}),
    );
    assert_eq!(reply["status"], "not_found");
    assert!(reply.get("certificate").is_none());
    let reply = client.request("zero", json!({"variables":0,"hypotheses":[],"goal":[]}));
    assert_eq!(reply["status"], "ok");
    assert_eq!(reply["certificate"]["cofactors"], json!([]));
    let reply = client.request(
        "constant",
        json!({"variables":0,"hypotheses":[[["-3/2",[]]]],"goal":[["6",[]]]}),
    );
    assert_eq!(reply["status"], "ok", "{reply}");
    assert_eq!(reply["certificate"]["cofactors"], json!([[["-4", []]]]));
    client.close();
}

// Reference multiplication on coefficient maps: no Gröbner basis, no
// division, and no engine polynomial code in this check.
type Polynomial = BTreeMap<Vec<u32>, Rational>;

fn polynomial(value: &Value, variables: usize) -> Polynomial {
    let run = Run::unlimited();
    let mut previous = None;
    value
        .as_array()
        .unwrap()
        .iter()
        .map(|term| {
            let text = term[0].as_str().unwrap();
            let (n, d) = text.split_once('/').unwrap_or((text, "1"));
            let q = Rational::new(
                Integer::parse_decimal(n, &run).unwrap(),
                Integer::parse_decimal(d, &run).unwrap(),
                &run,
            )
            .unwrap();
            assert!(!q.is_zero());
            assert_eq!(q.to_string(), text);
            let powers: Vec<(usize, u32)> = serde_json::from_value(term[1].clone()).unwrap();
            assert!(powers.windows(2).all(|w| w[0].0 < w[1].0));
            assert!(previous.as_ref().is_none_or(|last| last < &powers));
            let mut dense = vec![0; variables];
            for &(i, e) in &powers {
                assert!(e > 0);
                dense[i] = e;
            }
            previous = Some(powers);
            (dense, q)
        })
        .collect()
}

fn multiply_back(cofactors: &[Value], hypotheses: &[Value], variables: usize) -> Polynomial {
    let mut result = Polynomial::new();
    let run = Run::unlimited();
    for (cofactor, hypothesis) in cofactors.iter().zip(hypotheses) {
        let hypothesis = polynomial(hypothesis, variables);
        for (m, a) in polynomial(cofactor, variables) {
            for (n, b) in &hypothesis {
                let powers = m.iter().zip(n).map(|(i, j)| i + j).collect();
                let coefficient = result.entry(powers).or_insert(Rational::ZERO);
                *coefficient = coefficient
                    .add(&a.multiply(b, &run).unwrap(), &run)
                    .unwrap();
            }
        }
    }
    result.retain(|_, q| !q.is_zero());
    result
}

#[test]
#[ignore = "slow: starts and talks to oracle processes"]
fn malformed_payload_and_frame_are_error_values() {
    let mut client = Client::spawn(&[]);
    client.hello();
    for goal in [
        json!([["2/4", []]]),
        json!([["0", []]]),
        json!([["1/0", []]]),
        json!([["1", [[2, 1]]]]),
        json!([["1", [[0, 1.0]]]]),
        json!([["1", [[1, 1], [0, 1]]]]),
        json!([["1", [[0, 1]]], ["1", []]]),
        json!([["1", []], ["2", []]]),
    ] {
        error(
            client.request(
                "malformed",
                json!({"variables":2,"hypotheses":[],"goal":goal}),
            ),
            "invalid_input",
        );
    }
    let unknown = client.exchange(
        json!({"protocol":"angreal/0","type":"request","id":"unknown","kind":"other","input":{}}),
    );
    assert_eq!(unknown["kind"], "other");
    error(unknown, "unsupported");
    let valid = client.request(
        "still-alive",
        json!({"variables":1,"hypotheses":[],"goal":[]}),
    );
    assert_eq!(valid["status"], "ok");
    client.send(b"{not JSON}\n");
    let reply = client.receive();
    assert_eq!(reply["type"], "response");
    error(reply, "invalid_input");
    client.close();

    let mut client = Client::spawn(&[]);
    let wrong = client.exchange(json!({"protocol":"angreal/999", "type":"hello", "id":"wrong"}));
    assert_eq!(wrong["type"], "hello_result");
    assert_eq!(wrong["error"]["code"], "invalid_input");
    client.close();
}

#[test]
#[ignore = "slow: starts and cancels oracle processes"]
fn deadline_is_an_error_and_client_cancellation_discards_the_child() {
    // Expanding the quotient of x^N by x - 1 would take N steps.
    let hard = json!({"variables":1, "hypotheses":[[["-1",[]],["1",[[0,1]]]]],
        "goal":[["1",[[0,100000000]]]]});
    let mut client = Client::spawn(&["--timeout-ms", "10"]);
    client.hello();
    let reply = client.request("deadline", hard.clone());
    assert!(
        reply["error"]["message"]
            .as_str()
            .unwrap_or_default()
            .contains("time limit"),
        "{reply}"
    );
    error(reply, "resource_limit");
    client.close();

    let mut cancelled = Client::spawn(&[]);
    cancelled.hello();
    // The client cancels an outstanding request by killing the child, not
    // by putting a second message on the same stream.
    let work = request("cancel", hard);
    cancelled.send(format!("{work}\n").as_bytes());
    cancelled.child.kill().unwrap();
    assert!(!cancelled.child.wait().unwrap().success());
    assert_eq!(
        cancelled.output.recv_timeout(WAIT),
        Err(RecvTimeoutError::Disconnected)
    );

    let mut replacement = Client::spawn(&[]);
    replacement.hello();
    let reply = replacement.request(
        "restart",
        json!({"variables":1,"hypotheses":[[["1",[[0,1]]]]],"goal":[["1",[[0,2]]]]}),
    );
    assert_eq!(reply["status"], "ok");
    assert_eq!(
        reply["certificate"]["cofactors"],
        json!([[["1", [[0, 1]]]]])
    );
    replacement.close();
}

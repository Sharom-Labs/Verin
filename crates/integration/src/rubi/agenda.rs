//! Depth-first Rubi agenda. Each heap frame is a goal's continuation:
//! replacing a residual, combining summands, or finishing a case split.
//! A frame can only await a request. It does not poll its child: the loop
//! below pushes that child, then returns its result to the parent frame.
//! A frame's parent is its predecessor in the vector. `async` generates
//! the continuation state, but the agenda schedules it synchronously (no
//! executor, threads, or external wakeups).

use std::cell::Cell;
use std::future::{Future, poll_fn};
use std::task::{Context, Poll, Waker};

use verin_kernel::{Error, Expr};

use super::Rubi;

type Answer = Result<Option<Expr>, Error>;

#[derive(Default)]
pub(super) struct Agenda {
    child: Cell<Option<Request>>,
    answer: Cell<Option<Answer>>,
}

struct Request {
    integrand: Expr,
    depth: u32,
}

impl Agenda {
    pub(super) fn search(rubi: &Rubi<'_, '_, '_>, f: Expr) -> Answer {
        let agenda = Self::default();
        let mut frames = vec![Box::pin(rubi.integrate(&agenda, f, 0))];
        let mut cx = Context::from_waker(Waker::noop());
        loop {
            match frames.last_mut().expect("root goal").as_mut().poll(&mut cx) {
                Poll::Ready(answer) => {
                    frames.pop();
                    if frames.is_empty() {
                        return answer;
                    }
                    agenda.answer.set(Some(answer));
                }
                Poll::Pending => {
                    let Request { integrand, depth } =
                        agenda.child.take().expect("pending goal requests a child");
                    frames.push(Box::pin(rubi.integrate(&agenda, integrand, depth)));
                }
            }
        }
    }

    pub(super) async fn solve(&self, f: Expr, depth: u32) -> Answer {
        let mut request = Some(Request {
            integrand: f,
            depth,
        });
        poll_fn(|_| match request.take() {
            Some(request) => {
                self.child.set(Some(request));
                Poll::Pending
            }
            None => Poll::Ready(self.answer.take().expect("child goal returned an answer")),
        })
        .await
    }
}

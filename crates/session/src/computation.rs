//! A paused computation owns its worker and a reference to the generation.
//! The rendezvous stops the worker *inside* the recorder, not after force.
use crate::{fields, invalid, step};
use std::cell::Cell;
use std::sync::{
    Arc, Mutex, RwLock,
    mpsc::{self, Receiver, SyncSender},
};
use std::thread::JoinHandle;
use verin::{
    CancelToken, ConstructionRecord, Ctx, Error, ErrorKind, Expr, NodeView, OperationId, Recorder,
    Settings, Step, Value, Workspace,
};
use verin_checking::{RecordedStep, Recording};

pub type Shared = Arc<RwLock<Generation>>;
pub struct Generation {
    pub workspace: Arc<Workspace>,
    pub epoch: u16,
}
impl Generation {
    pub fn shared(workspace: Arc<Workspace>) -> Shared {
        Arc::new(RwLock::new(Self {
            workspace,
            epoch: 0,
        }))
    }
    pub fn restart(&mut self) -> Result<(), Error> {
        let epoch = self
            .epoch
            .checked_add(1)
            .ok_or_else(|| invalid("workspace", "generation exhausted; create a new workspace"))?;
        Arc::get_mut(&mut self.workspace)
            .ok_or_else(|| {
                invalid(
                    "workspace",
                    "finish or close the stepped computation before restart",
                )
            })?
            .restart();
        self.epoch = epoch;
        Ok(())
    }
}

enum Request {
    Force(Expr),
    Call(OperationId, Vec<Value>),
    Save(String, Value, bool),
    Load(String),
}
struct Invocation {
    request: Request,
    settings: Arc<Settings>,
}
impl Invocation {
    fn execute(&self, ctx: &Ctx<'_>) -> Result<Value, Error> {
        ctx.with_settings(self.settings.clone(), |ctx| match &self.request {
            Request::Force(e) => ctx.force(*e).map(Value::Expr),
            Request::Call(id, args) => ctx.call(*id, args),
            Request::Save(path, labels, include_cache) => {
                crate::save(ctx, path, labels, *include_cache)
            }
            Request::Load(path) => crate::load(ctx, path),
        })
    }
}
#[derive(Default)]
struct Journal {
    trace: Arc<Recording>,
    interrupted: Cell<Option<Invocation>>,
}

fn limited<T>(result: &Result<T, Error>) -> bool {
    matches!(
        result,
        Err(Error {
            kind: ErrorKind::LimitReached { .. },
            ..
        })
    )
}

impl Journal {
    fn save(&self, ctx: &Ctx<'_>, request: Request) {
        self.interrupted.set(Some(Invocation {
            request,
            settings: ctx.settings().clone(),
        }));
    }
}

#[derive(Default)]
pub struct Session {
    epoch: u16,
    journal: Journal,
    observable: Option<Arc<Settings>>,
    resume: Option<Invocation>,
    cursor: Option<Cursor>,
}
impl Session {
    pub fn enter(&mut self, epoch: u16) {
        if self.epoch != epoch {
            *self = Self {
                epoch,
                ..Default::default()
            };
        }
    }
    pub fn run<T>(
        &mut self,
        ctx: &Ctx<'_>,
        body: impl FnOnce(&Ctx<'_>, &mut Self) -> Result<T, Error>,
    ) -> Result<T, Error> {
        self.journal.interrupted.take();
        let result = if ctx.settings().recording {
            ctx.with_recorder(self.journal.trace.clone(), |ctx| body(ctx, self))
        } else {
            body(ctx, self)
        };
        let interrupted = self.journal.interrupted.take();
        if interrupted.is_some() || limited(&result) {
            // Even an OK expression result can represent an interrupted call.
            // Never attach an older invocation to an unrelated limit.
            self.resume = interrupted;
        }
        result
    }
    /// Keep a lazy call observable by a later stepper even when created
    /// outside a recording. The recorder is attached only by the observer;
    /// merely enabling the bit does not record anything (Ctx::recording).
    pub fn binding<T>(
        &mut self,
        ctx: &Ctx<'_>,
        body: impl FnOnce(&verin::Resumable<'_, '_>) -> T,
    ) -> T {
        let interrupted =
            |id, args: &[Value]| self.journal.save(ctx, Request::Call(id, args.to_vec()));
        if ctx.settings().recording {
            return body(&verin::Resumable {
                ctx,
                interrupted: &interrupted,
            });
        }
        let settings = Settings {
            recording: true,
            ..ctx.settings().as_ref().clone()
        };
        if self.observable.as_deref() != Some(&settings) {
            self.observable = Some(Arc::new(settings));
        }
        ctx.with_settings(self.observable.as_ref().unwrap().clone(), |ctx| {
            body(&verin::Resumable {
                ctx,
                interrupted: &interrupted,
            })
        })
    }
    /// Reify an interrupted expression as an ordinary pending handle. The
    /// generic continuation also covers results that cannot be expressions.
    pub fn pending(&self, ctx: &Ctx<'_>, expression: impl FnOnce(&str) -> bool) -> Option<Expr> {
        let invocation = self.resume.as_ref()?;
        match &invocation.request {
            Request::Force(e) => Some(*e),
            Request::Call(id, args) if expression(ctx.registry().operation_name(*id)) => ctx
                .pending(verin::PendingSpec {
                    operation: *id,
                    arguments: args.clone(),
                    settings: Arc::new(Settings {
                        recording: true,
                        ..invocation.settings.as_ref().clone()
                    }),
                    facts: Default::default(),
                })
                .ok(),
            _ => None,
        }
    }
    pub fn resume(&mut self, ctx: &Ctx<'_>) -> Result<Value, Error> {
        let invocation = self
            .resume
            .take()
            .ok_or_else(|| invalid("resume", "run a computation up to a limit first"))?;
        let result = invocation.execute(ctx);
        if limited(&result) {
            // Keep the original request and captured settings across retries,
            // rather than the inner operation that happened to hit the limit.
            self.journal.interrupted.set(Some(invocation));
        }
        result
    }
    pub fn evaluate(&mut self, ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
        let result = ctx.force(e);
        if limited(&result) {
            self.journal.save(ctx, Request::Force(e));
        }
        result
    }
    pub fn save(
        &mut self,
        ctx: &Ctx<'_>,
        path: &str,
        labels: &Value,
        include_cache: bool,
    ) -> Result<Value, Error> {
        let result = crate::save(ctx, path, labels, include_cache);
        if limited(&result) {
            self.journal.save(
                ctx,
                Request::Save(path.to_owned(), labels.clone(), include_cache),
            );
        }
        result
    }
    pub fn load(&mut self, ctx: &Ctx<'_>, path: &str) -> Result<Value, Error> {
        let result = crate::load(ctx, path);
        if limited(&result) {
            self.journal.save(ctx, Request::Load(path.to_owned()));
        }
        result
    }
    pub fn close(&mut self) {
        self.cursor = None;
    }
    pub fn next(
        &mut self,
        ctx: &Ctx<'_>,
        workspace: &Arc<Workspace>,
        e: Expr,
    ) -> Result<Value, Error> {
        if !matches!(ctx.view(e)?, NodeView::Pending(_)) {
            return Err(invalid("expression", "pass a lazy expression"));
        }
        if let Some(cursor) = &self.cursor {
            if cursor.expression != e {
                return Err(invalid("expression", "close the current computation first"));
            }
            let _ = cursor.advance.send(());
        } else {
            self.cursor = Some(Cursor::start(ctx, workspace.clone(), e)?);
        }
        match self.cursor.as_ref().unwrap().events.recv() {
            Ok(Event::Yield(s)) => {
                self.journal.append(&s);
                Ok(fields([("step", step(ctx, &s)?)]))
            }
            Ok(Event::Done(result)) => {
                self.close();
                if limited(&result) {
                    self.journal.save(ctx, Request::Force(e));
                }
                Ok(fields([("result", Value::Expr(result?))]))
            }
            Err(_) => {
                self.close();
                Err(Error::new(
                    ErrorKind::Internal,
                    "step worker failed; please report this bug",
                ))
            }
        }
    }
}
impl Journal {
    fn append(&self, s: &RecordedStep) {
        match s {
            RecordedStep::Operation(op) => self.trace.record(op.clone()),
            RecordedStep::Construction(c) => self.trace.record_construction(&c.as_record()),
        }
    }
}
enum Event {
    Yield(Box<RecordedStep>),
    Done(Result<Expr, Error>),
}
struct Pause {
    events: SyncSender<Event>,
    advance: Mutex<Receiver<()>>,
}
impl Pause {
    fn emit(&self, s: RecordedStep) {
        let wait = self.advance.lock().unwrap();
        if self.events.send(Event::Yield(Box::new(s))).is_ok() {
            let _ = wait.recv();
        }
    }
}
impl Recorder for Pause {
    fn record(&self, s: Step) {
        self.emit(RecordedStep::Operation(s))
    }
    fn record_construction(&self, c: &ConstructionRecord<'_>) {
        self.emit(RecordedStep::Construction(c.to_step()))
    }
}
struct Cursor {
    expression: Expr,
    advance: mpsc::Sender<()>,
    events: Receiver<Event>,
    stop: CancelToken,
    worker: Option<JoinHandle<()>>,
}
impl Cursor {
    fn start(ctx: &Ctx<'_>, workspace: Arc<Workspace>, expression: Expr) -> Result<Self, Error> {
        let (run, stop) = ctx.run().child();
        let (send, events) = mpsc::sync_channel(0);
        let (advance, wait) = mpsc::channel();
        let settings = Arc::new(Settings {
            recording: true,
            ..ctx.settings().as_ref().clone()
        });
        let worker = std::thread::Builder::new()
            .spawn(move || {
                let pause = Arc::new(Pause {
                    events: send.clone(),
                    advance: Mutex::new(wait),
                });
                let result = workspace.run(settings, &run, |ctx| {
                    ctx.with_recorder(pause, |ctx| ctx.force(expression))
                });
                let _ = send.send(Event::Done(result));
            })
            .map_err(|err| {
                invalid(
                    "threads",
                    format!("cannot start step worker: {err}; free resources and retry"),
                )
            })?;
        Ok(Self {
            expression,
            advance,
            events,
            stop,
            worker: Some(worker),
        })
    }
}
impl Drop for Cursor {
    fn drop(&mut self) {
        self.stop.cancel();
        // Disconnect both directions before joining, even midway through a yield.
        self.events = mpsc::channel().1;
        self.advance = mpsc::channel().0;
        if let Some(worker) = self.worker.take() {
            let _ = worker.join();
        }
    }
}

impl Session {
    pub fn steps(&self, ctx: &Ctx<'_>) -> Result<Value, Error> {
        self.journal
            .trace
            .steps()
            .iter()
            .map(|s| step(ctx, s))
            .collect::<Result<Vec<_>, _>>()
            .map(Value::List)
    }
    pub fn certificate(&self, ctx: &Ctx<'_>, e: Expr) -> Result<Value, Error> {
        ctx.check_handle(e)?;
        let trace = &self.journal.trace;
        let cert = if let Some(required) = ctx.settings().minimum_evidence {
            let (cert, level) = trace.certify(ctx, e)?;
            if level > required {
                return Err(Error::new(
                    ErrorKind::InsufficientEvidence,
                    format!(
                        "reached {level:?}, need {required:?}; choose a weaker minimum or another method"
                    ),
                ));
            }
            cert
        } else {
            trace.certificate(ctx, e)?
        };
        Ok(Value::Certificate(Box::new(cert)))
    }
}

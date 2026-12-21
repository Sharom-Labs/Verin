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
    CallOutcome, CallResultKind, CancelToken, ConstructionRecord, Ctx, Error, ErrorKind, Expr,
    NodeView, OperationId, Recorder, Settings, Step, Value, Workspace, capture_interrupt,
    evaluate_outcome, run_intrinsic, run_operation,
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
    fn execute(&self, ctx: &Ctx<'_>) -> Result<CallOutcome, Error> {
        ctx.with_settings(self.settings.clone(), |ctx| match &self.request {
            Request::Force(e) => evaluate(ctx, *e),
            Request::Call(id, args) => run_operation(ctx, *id, args, Default::default()),
            Request::Save(path, labels, include_cache) => save(ctx, path, labels, *include_cache),
            Request::Load(path) => load(ctx, path),
        })
    }
}

fn evaluate(ctx: &Ctx<'_>, e: Expr) -> Result<CallOutcome, Error> {
    evaluate_outcome(ctx, "evaluate", e)
}

fn save(
    ctx: &Ctx<'_>,
    path: &str,
    labels: &Value,
    include_cache: bool,
) -> Result<CallOutcome, Error> {
    run_intrinsic(
        ctx,
        "save",
        &[
            Value::Text(path.to_owned()),
            labels.clone(),
            Value::Bool(include_cache),
        ],
        Default::default(),
        |ctx| crate::save(ctx, path, labels, include_cache),
    )
}

fn load(ctx: &Ctx<'_>, path: &str) -> Result<CallOutcome, Error> {
    run_intrinsic(
        ctx,
        "load",
        &[Value::Text(path.to_owned())],
        Default::default(),
        |ctx| crate::load(ctx, path),
    )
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
            kind: ErrorKind::Interrupted { .. } | ErrorKind::Incomplete { .. },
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
    observable: Option<(Arc<Settings>, Arc<Settings>)>,
    resume: Option<Invocation>,
    cursor: Option<Cursor>,
}
/// The native outcome of advancing the shared lazy stepper.
pub enum Advance {
    Step(Box<RecordedStep>),
    Result(Value),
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
        let settings = ctx.settings();
        if !self
            .observable
            .as_ref()
            .is_some_and(|(source, _)| Arc::ptr_eq(source, settings))
        {
            let observable = Settings {
                recording: true,
                ..settings.as_ref().clone()
            };
            self.observable = Some((settings.clone(), Arc::new(observable)));
        }
        let (_, observable) = self.observable.as_ref().unwrap();
        ctx.with_settings(observable.clone(), |ctx| {
            body(&verin::Resumable {
                ctx,
                interrupted: &interrupted,
            })
        })
    }
    pub fn resume(&mut self, ctx: &Ctx<'_>) -> Result<Value, Error> {
        let invocation = self
            .resume
            .take()
            .ok_or_else(|| invalid("resume", "run a computation up to a limit first"))?;
        let outcome = invocation.execute(ctx)?;
        if matches!(outcome, CallOutcome::Incomplete(_)) {
            self.journal.interrupted.set(Some(invocation));
        }
        outcome.into_typed(ctx, CallResultKind::Other)
    }
    pub fn evaluate(&mut self, ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
        let outcome = evaluate(ctx, e)?;
        if let CallOutcome::Incomplete(part) = outcome {
            self.journal
                .save(ctx, Request::Force(verin::pending_budget_source(ctx, e)?));
            return Ok(part);
        }
        let CallOutcome::Value(Value::Expr(result)) = outcome else {
            unreachable!("evaluation always returns an expression");
        };
        Ok(result)
    }
    pub fn save(
        &mut self,
        ctx: &Ctx<'_>,
        path: &str,
        labels: &Value,
        include_cache: bool,
    ) -> Result<Value, Error> {
        let outcome = save(ctx, path, labels, include_cache)?;
        if matches!(outcome, CallOutcome::Incomplete(_)) {
            self.journal.save(
                ctx,
                Request::Save(path.to_owned(), labels.clone(), include_cache),
            );
        }
        outcome.into_typed(ctx, CallResultKind::Other)
    }
    pub fn load(&mut self, ctx: &Ctx<'_>, path: &str) -> Result<Value, Error> {
        let outcome = load(ctx, path)?;
        if matches!(outcome, CallOutcome::Incomplete(_)) {
            self.journal.save(ctx, Request::Load(path.to_owned()));
        }
        outcome.into_typed(ctx, CallResultKind::Other)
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
        match self.advance(ctx, workspace, e)? {
            Advance::Step(s) => Ok(fields([("step", step(ctx, &s)?)])),
            Advance::Result(result) => Ok(fields([("result", result)])),
        }
    }
    pub fn advance(
        &mut self,
        ctx: &Ctx<'_>,
        workspace: &Arc<Workspace>,
        e: Expr,
    ) -> Result<Advance, Error> {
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
                Ok(Advance::Step(s))
            }
            Ok(Event::Done(result)) => {
                self.close();
                let outcome =
                    capture_interrupt(ctx, "step", &[Value::Expr(e)], result.map(Value::Expr))?;
                if matches!(outcome, CallOutcome::Incomplete(_)) {
                    self.journal
                        .save(ctx, Request::Force(verin::pending_budget_source(ctx, e)?));
                }
                Ok(Advance::Result(
                    outcome.into_typed(ctx, CallResultKind::Other)?,
                ))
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
                    ctx.with_recorder(pause, |ctx| ctx.force_recorded(expression))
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
        let cert = if ctx.settings().minimum_evidence.is_some() {
            trace.certify(ctx, e)?.0
        } else {
            trace.certificate(ctx, e)?
        };
        Ok(Value::Certificate(Box::new(cert)))
    }
}

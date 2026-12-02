//! Collect spock traces from `tracing` events and spans.
//!
//! Production code only needs `tracing` — no dependency on `spock_trace`:
//!
//! ```no_run
//! // In production code:
//! tracing::info!(target: "spock", event = "init", x = 0, done = "[]");
//! tracing::info!(target: "spock", action = "incr", arg = "a", x = 1);
//! ```
//!
//! In `cargo test`, capture those events on the current thread (safe under parallel tests) and
//! check them against the spec:
//!
//! ```no_run
//! let run = spock_trace::tracing::capture();
//! // ... exercise code under test ...
//! run.check("specs/counter.spock", Some("two")).unwrap();
//! ```
//!
//! For existing `tracing_subscriber` pipelines, compose [`Layer`] directly:
//! `tracing_subscriber::registry().with(spock_trace::tracing::Layer::new(trace))`.

use std::{
    collections::BTreeMap,
    fmt, io,
    sync::{
        Mutex,
        atomic::{AtomicU64, Ordering},
    },
};

use serde_json::{Number, Value};
use tracing::{
    Dispatch, Event, Level as TracingLevel, Subscriber,
    field::{Field, Visit},
    span::{Attributes, Id, Record},
    subscriber::{DefaultGuard, SetGlobalDefaultError},
};
use tracing_subscriber::{
    Layer as SubscriberLayer,
    layer::{Context, SubscriberExt},
    registry::LookupSpan,
};

use crate::{
    AsTrace, CapturedRecord, CapturedSpan, Level, TargetFilter, Trace, TraceEvent,
    event::{Mapper, default_mapper, parse_debug_field, parse_str_field},
};

#[cfg(feature = "check")]
use crate::{Matched, Rejected, check::DropExpectation};
#[cfg(feature = "check")]
use std::path::Path;

/// A `tracing_subscriber::Layer` that turns matching `tracing` events into lines of a [`Trace`].
#[derive(Clone)]
pub struct Layer {
    trace: Trace,
    target: TargetFilter,
    mapper: Mapper,
}

impl Layer {
    /// A layer that records events targeting `"spock"` or `"spock::*"` into `trace` using
    /// spock's default field conventions (see [`CapturedRecord::into_default_event`]).
    pub fn new(trace: Trace) -> Self {
        Self { trace, target: TargetFilter::default(), mapper: default_mapper() }
    }

    /// Filters events to `target == prefix` or `target.starts_with("{prefix}::")`.
    pub fn with_target(mut self, prefix: impl Into<String>) -> Self {
        self.target = TargetFilter::Prefix(prefix.into());
        self
    }

    /// Inspects events from every `tracing` target (typically combined with [`Self::with_mapper`]).
    pub fn all_targets(mut self) -> Self {
        self.target = TargetFilter::All;
        self
    }

    /// Supplies a custom mapper translating domain `tracing` events (and their enclosing spans)
    /// into [`TraceEvent`]s. Return `None` to ignore an event.
    pub fn with_mapper(
        mut self,
        mapper: impl Fn(&CapturedRecord) -> Option<TraceEvent> + Send + Sync + 'static,
    ) -> Self {
        self.mapper = std::sync::Arc::new(mapper);
        self
    }

    /// The [`Trace`] this layer records into.
    pub fn trace(&self) -> &Trace {
        &self.trace
    }

    /// Builds a standalone `tracing::Dispatch` backed by this layer, suitable for sharing across
    /// spawned worker threads via `tracing::dispatcher::with_default(&dispatch, || ...)`.
    pub fn into_dispatch(self) -> Dispatch {
        Dispatch::new(tracing_subscriber::registry().with(self))
    }

    /// Installs this layer as the current thread's default `tracing` subscriber until the
    /// returned [`Guard`] is dropped. Safe to use in parallel `cargo test` runs.
    pub fn install_default(self) -> Guard {
        let trace = self.trace.clone();
        let subscriber = tracing_subscriber::registry().with(self);
        let guard = tracing::subscriber::set_default(subscriber);
        Guard {
            trace,
            guard: Some(guard),
            #[cfg(feature = "check")]
            expectation: None,
        }
    }

    /// Registers this layer with spock's process-wide `tracing` router so events emitted from
    /// spawned worker threads (such as multi-threaded `#[tokio::test]` runtimes) are captured
    /// until the returned [`GlobalGuard`] is dropped.
    ///
    /// Returns `Err` if another global `tracing` subscriber was already installed in this
    /// process; in that case compose [`Layer`] directly into your existing subscriber.
    pub fn try_install_global(self) -> Result<GlobalGuard, SetGlobalDefaultError> {
        ensure_tracing_router()?;
        let trace = self.trace.clone();
        let id = NEXT_TRACING_SINK_ID.fetch_add(1, Ordering::Relaxed);
        let mut sinks = TRACING_SINKS.lock().unwrap_or_else(|p| p.into_inner());
        sinks.push(GlobalTracingSink { id, layer: self });
        Ok(GlobalGuard {
            trace,
            id,
            active: true,
            #[cfg(feature = "check")]
            expectation: None,
        })
    }

    /// Same as [`Self::try_install_global`], panicking if a different global `tracing`
    /// subscriber was already installed in this process.
    pub fn install_global(self) -> GlobalGuard {
        self.try_install_global().expect(
            "a different global tracing subscriber is already installed; compose \
             `spock_trace::tracing::Layer` into your subscriber instead",
        )
    }
}

impl fmt::Debug for Layer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Layer").field("target", &self.target).field("trace", &self.trace).finish()
    }
}

/// Active thread-scoped `tracing` capture guard. Dropping it restores the previous subscriber
/// and, if configured with [`Self::check_on_drop`] or [`expect`], validates the trace.
pub struct Guard {
    trace: Trace,
    guard: Option<DefaultGuard>,
    #[cfg(feature = "check")]
    expectation: Option<DropExpectation>,
}

impl fmt::Debug for Guard {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Guard").field("trace", &self.trace).finish()
    }
}

impl AsTrace for Guard {
    fn as_trace(&self) -> &Trace {
        &self.trace
    }
}

impl Guard {
    /// The [`Trace`] being collected.
    pub fn trace(&self) -> &Trace {
        &self.trace
    }

    /// Consumes the guard, restoring the previous subscriber without running any drop check,
    /// and returns the recorded [`Trace`].
    pub fn into_trace(mut self) -> Trace {
        #[cfg(feature = "check")]
        {
            self.expectation = None;
        }
        self.guard.take();
        self.trace.clone()
    }

    /// Checks the collected trace against `model` of `spec` (or its only model).
    #[cfg(feature = "check")]
    pub fn check(&self, spec: impl AsRef<Path>, model: Option<&str>) -> Result<Matched, Rejected> {
        self.trace.check(spec, model)
    }

    /// Asserts that the collected trace conforms to `model` of `spec`.
    #[cfg(feature = "check")]
    #[track_caller]
    pub fn assert_conforms(&self, spec: impl AsRef<Path>, model: Option<&str>) -> Matched {
        self.trace.assert_conforms(spec, model)
    }

    /// Asserts that the collected trace diverges from `model` of `spec`.
    #[cfg(feature = "check")]
    #[track_caller]
    pub fn assert_diverges(&self, spec: impl AsRef<Path>, model: Option<&str>) -> Rejected {
        self.trace.assert_diverges(spec, model)
    }

    /// Automatically verifies the captured trace against `spec` / `model` when this guard is
    /// dropped (unless the thread is already panicking).
    #[cfg(feature = "check")]
    pub fn check_on_drop(mut self, spec: impl AsRef<Path>, model: Option<&str>) -> Self {
        self.expectation = Some(DropExpectation::new(spec, model));
        self
    }

    /// Stops capturing immediately, disarms any drop check, and validates against the
    /// configured expectation (returning [`Matched`] or [`Rejected`]).
    #[cfg(feature = "check")]
    pub fn finish(mut self) -> Result<Matched, Rejected> {
        self.guard.take();
        let expectation = self
            .expectation
            .take()
            .expect("Guard::finish requires check_on_drop(...) or tracing::expect(...)");
        expectation.verify(&self.trace)
    }
}

impl Drop for Guard {
    fn drop(&mut self) {
        self.guard.take();
        #[cfg(feature = "check")]
        if let Some(expectation) = self.expectation.take() {
            expectation.verify_on_drop(&self.trace);
        }
    }
}

/// Active process-wide `tracing` capture guard for multi-threaded tests (including
/// multi-threaded `#[tokio::test]` runtimes). Dropping it unregisters this sink and, if
/// configured with [`Self::check_on_drop`] or [`expect_global`], validates the trace.
pub struct GlobalGuard {
    trace: Trace,
    id: u64,
    active: bool,
    #[cfg(feature = "check")]
    expectation: Option<DropExpectation>,
}

impl fmt::Debug for GlobalGuard {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GlobalGuard").field("id", &self.id).field("trace", &self.trace).finish()
    }
}

impl AsTrace for GlobalGuard {
    fn as_trace(&self) -> &Trace {
        &self.trace
    }
}

impl GlobalGuard {
    /// The [`Trace`] being collected across threads.
    pub fn trace(&self) -> &Trace {
        &self.trace
    }

    /// Unregisters this sink without running any drop check and returns the recorded [`Trace`].
    pub fn into_trace(mut self) -> Trace {
        #[cfg(feature = "check")]
        {
            self.expectation = None;
        }
        self.unregister();
        self.trace.clone()
    }

    /// Checks the collected trace against `model` of `spec` (or its only model).
    #[cfg(feature = "check")]
    pub fn check(&self, spec: impl AsRef<Path>, model: Option<&str>) -> Result<Matched, Rejected> {
        self.trace.check(spec, model)
    }

    /// Asserts that the collected trace conforms to `model` of `spec`.
    #[cfg(feature = "check")]
    #[track_caller]
    pub fn assert_conforms(&self, spec: impl AsRef<Path>, model: Option<&str>) -> Matched {
        self.trace.assert_conforms(spec, model)
    }

    /// Asserts that the collected trace diverges from `model` of `spec`.
    #[cfg(feature = "check")]
    #[track_caller]
    pub fn assert_diverges(&self, spec: impl AsRef<Path>, model: Option<&str>) -> Rejected {
        self.trace.assert_diverges(spec, model)
    }

    /// Automatically verifies the captured trace against `spec` / `model` when this guard is
    /// dropped (unless the thread is already panicking).
    #[cfg(feature = "check")]
    pub fn check_on_drop(mut self, spec: impl AsRef<Path>, model: Option<&str>) -> Self {
        self.expectation = Some(DropExpectation::new(spec, model));
        self
    }

    /// Stops capturing immediately, disarms any drop check, and validates against the
    /// configured expectation.
    #[cfg(feature = "check")]
    pub fn finish(mut self) -> Result<Matched, Rejected> {
        self.unregister();
        let expectation = self.expectation.take().expect(
            "GlobalGuard::finish requires check_on_drop(...) or tracing::expect_global(...)",
        );
        expectation.verify(&self.trace)
    }

    fn unregister(&mut self) {
        if self.active {
            self.active = false;
            let mut sinks = TRACING_SINKS.lock().unwrap_or_else(|p| p.into_inner());
            sinks.retain(|sink| sink.id != self.id);
        }
    }
}

impl Drop for GlobalGuard {
    fn drop(&mut self) {
        self.unregister();
        #[cfg(feature = "check")]
        if let Some(expectation) = self.expectation.take() {
            expectation.verify_on_drop(&self.trace);
        }
    }
}

/// Starts capturing `tracing` events targeting `"spock"` / `"spock::*"` on the current thread
/// into a fresh in-memory [`Trace`].
pub fn capture() -> Guard {
    Layer::new(Trace::new()).install_default()
}

/// Starts capturing `tracing` events targeting `"spock"` / `"spock::*"` on the current thread
/// into `trace`.
pub fn capture_to(trace: Trace) -> Guard {
    Layer::new(trace).install_default()
}

/// Starts capturing `tracing` events for a test named `name`.
///
/// Honors `SPOCK_TRACE_DIR`: when set, streams each event to `$SPOCK_TRACE_DIR/<name>.jsonl`
/// so `spock trace` can validate the emitted file after `cargo test`.
pub fn capture_for_test(name: &str) -> io::Result<Guard> {
    Ok(capture_to(Trace::for_test(name)?))
}

/// Starts capturing `tracing` events targeting `"spock"` / `"spock::*"` across all threads
/// (for multi-threaded or `#[tokio::test(flavor = "multi_thread")]` tests).
pub fn capture_global() -> GlobalGuard {
    Layer::new(Trace::new()).install_global()
}

/// Starts capturing `tracing` events across all threads into `trace`.
pub fn capture_global_to(trace: Trace) -> GlobalGuard {
    Layer::new(trace).install_global()
}

/// Starts capturing `tracing` events across all threads for a test named `name`, honoring
/// `SPOCK_TRACE_DIR`.
pub fn capture_global_for_test(name: &str) -> io::Result<GlobalGuard> {
    Ok(capture_global_to(Trace::for_test(name)?))
}

/// Captures `tracing` events on the current thread and automatically asserts conformance
/// against `spec` / `model` when the returned [`Guard`] is dropped.
#[cfg(feature = "check")]
pub fn expect(spec: impl AsRef<Path>, model: Option<&str>) -> Guard {
    capture().check_on_drop(spec, model)
}

/// Captures `tracing` events across all threads and automatically asserts conformance against
/// `spec` / `model` when the returned [`GlobalGuard`] is dropped.
#[cfg(feature = "check")]
pub fn expect_global(spec: impl AsRef<Path>, model: Option<&str>) -> GlobalGuard {
    capture_global().check_on_drop(spec, model)
}

#[cfg(feature = "check")]
impl crate::Spec<'_> {
    /// Captures `tracing` events on the current thread and verifies conformance on drop.
    pub fn expect_tracing(&self) -> Guard {
        expect(self.path, self.model)
    }

    /// Captures `tracing` events across all threads and verifies conformance on drop.
    pub fn expect_tracing_global(&self) -> GlobalGuard {
        expect_global(self.path, self.model)
    }
}

/// Runs `f` with `tracing` events targeting `"spock"` / `"spock::*"` captured into `trace`.
pub fn with_capture<R>(trace: Trace, f: impl FnOnce() -> R) -> R {
    let _guard = capture_to(trace);
    f()
}

struct GlobalTracingSink {
    id: u64,
    layer: Layer,
}

static TRACING_SINKS: Mutex<Vec<GlobalTracingSink>> = Mutex::new(Vec::new());
static TRACING_ROUTER_STATE: Mutex<Option<bool>> = Mutex::new(None);
static NEXT_TRACING_SINK_ID: AtomicU64 = AtomicU64::new(1);

struct GlobalRouterLayer;

impl<S> SubscriberLayer<S> for GlobalRouterLayer
where
    S: Subscriber + for<'lookup> LookupSpan<'lookup>,
{
    fn on_new_span(&self, attrs: &Attributes<'_>, id: &Id, ctx: Context<'_, S>) {
        if let Some(span) = ctx.span(id) {
            let mut visitor = FieldVisitor::default();
            attrs.record(&mut visitor);
            span.extensions_mut().insert(SpanFields(visitor.fields));
        }
    }

    fn on_record(&self, id: &Id, values: &Record<'_>, ctx: Context<'_, S>) {
        if let Some(span) = ctx.span(id) {
            let mut visitor = FieldVisitor::default();
            values.record(&mut visitor);
            let mut exts = span.extensions_mut();
            if let Some(existing) = exts.get_mut::<SpanFields>() {
                existing.0.extend(visitor.fields);
            } else {
                exts.insert(SpanFields(visitor.fields));
            }
        }
    }

    fn on_event(&self, event: &Event<'_>, ctx: Context<'_, S>) {
        let layers: Vec<Layer> = {
            let sinks = TRACING_SINKS.lock().unwrap_or_else(|p| p.into_inner());
            if sinks.is_empty() {
                return;
            }
            sinks.iter().map(|s| s.layer.clone()).collect()
        };
        for layer in layers {
            layer.on_event(event, ctx.clone());
        }
    }
}

fn ensure_tracing_router() -> Result<(), SetGlobalDefaultError> {
    let mut state = TRACING_ROUTER_STATE.lock().unwrap_or_else(|p| p.into_inner());
    if *state == Some(true) {
        return Ok(());
    }
    let subscriber = tracing_subscriber::registry().with(GlobalRouterLayer);
    match tracing::subscriber::set_global_default(subscriber) {
        Ok(()) => {
            *state = Some(true);
            Ok(())
        }
        Err(err) => {
            *state = Some(false);
            Err(err)
        }
    }
}

/// Span extension storing the fields attached to a `tracing` span.
#[derive(Default)]
struct SpanFields(BTreeMap<String, Value>);

impl<S> SubscriberLayer<S> for Layer
where
    S: Subscriber + for<'lookup> LookupSpan<'lookup>,
{
    fn on_new_span(&self, attrs: &Attributes<'_>, id: &Id, ctx: Context<'_, S>) {
        if let Some(span) = ctx.span(id) {
            let mut visitor = FieldVisitor::default();
            attrs.record(&mut visitor);
            span.extensions_mut().insert(SpanFields(visitor.fields));
        }
    }

    fn on_record(&self, id: &Id, values: &Record<'_>, ctx: Context<'_, S>) {
        if let Some(span) = ctx.span(id) {
            let mut visitor = FieldVisitor::default();
            values.record(&mut visitor);
            let mut exts = span.extensions_mut();
            if let Some(existing) = exts.get_mut::<SpanFields>() {
                existing.0.extend(visitor.fields);
            } else {
                exts.insert(SpanFields(visitor.fields));
            }
        }
    }

    fn on_event(&self, event: &Event<'_>, ctx: Context<'_, S>) {
        let meta = event.metadata();
        if !self.target.matches(meta.target()) {
            return;
        }
        let mut visitor = FieldVisitor::default();
        event.record(&mut visitor);

        let mut spans = Vec::new();
        if let Some(scope) = ctx.event_scope(event) {
            for span in scope.from_root() {
                let fields = span
                    .extensions()
                    .get::<SpanFields>()
                    .map(|sf| sf.0.clone())
                    .unwrap_or_default();
                spans.push(CapturedSpan {
                    name: span.name().to_owned(),
                    target: span.metadata().target().to_owned(),
                    fields,
                });
            }
        }

        let record = CapturedRecord {
            target: meta.target().to_owned(),
            level: map_level(*meta.level()),
            message: visitor.message,
            fields: visitor.fields,
            spans,
        };
        if let Some(trace_event) = (self.mapper)(&record) {
            self.trace.push(trace_event);
        }
    }
}

fn map_level(level: TracingLevel) -> Level {
    match level {
        TracingLevel::ERROR => Level::Error,
        TracingLevel::WARN => Level::Warn,
        TracingLevel::INFO => Level::Info,
        TracingLevel::DEBUG => Level::Debug,
        TracingLevel::TRACE => Level::Trace,
    }
}

#[derive(Default)]
struct FieldVisitor {
    message: Option<String>,
    fields: BTreeMap<String, Value>,
}

impl Visit for FieldVisitor {
    fn record_i64(&mut self, field: &Field, value: i64) {
        self.fields.insert(field.name().to_owned(), Value::Number(value.into()));
    }

    fn record_u64(&mut self, field: &Field, value: u64) {
        self.fields.insert(field.name().to_owned(), Value::Number(value.into()));
    }

    fn record_i128(&mut self, field: &Field, value: i128) {
        let json = i64::try_from(value)
            .map(|n| Value::Number(n.into()))
            .unwrap_or_else(|_| Value::String(value.to_string()));
        self.fields.insert(field.name().to_owned(), json);
    }

    fn record_u128(&mut self, field: &Field, value: u128) {
        let json = u64::try_from(value)
            .map(|n| Value::Number(n.into()))
            .unwrap_or_else(|_| Value::String(value.to_string()));
        self.fields.insert(field.name().to_owned(), json);
    }

    fn record_f64(&mut self, field: &Field, value: f64) {
        let json = Number::from_f64(value)
            .map(Value::Number)
            .unwrap_or_else(|| Value::String(value.to_string()));
        self.fields.insert(field.name().to_owned(), json);
    }

    fn record_bool(&mut self, field: &Field, value: bool) {
        self.fields.insert(field.name().to_owned(), Value::Bool(value));
    }

    fn record_str(&mut self, field: &Field, value: &str) {
        if field.name() == "message" {
            self.message = Some(value.to_owned());
        } else {
            self.fields.insert(field.name().to_owned(), parse_str_field(value));
        }
    }

    fn record_debug(&mut self, field: &Field, value: &dyn fmt::Debug) {
        let formatted = format!("{value:?}");
        if field.name() == "message" {
            self.message = Some(formatted);
        } else {
            self.fields.insert(field.name().to_owned(), parse_debug_field(&formatted));
        }
    }
}

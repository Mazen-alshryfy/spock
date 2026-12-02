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

use std::{collections::BTreeMap, fmt, io};

use serde_json::{Number, Value};
use tracing::{
    Dispatch, Event, Level as TracingLevel, Subscriber,
    field::{Field, Visit},
    span::{Attributes, Id, Record},
    subscriber::DefaultGuard,
};
use tracing_subscriber::{
    Layer as SubscriberLayer,
    layer::{Context, SubscriberExt},
    registry::LookupSpan,
};

use crate::{
    CapturedRecord, CapturedSpan, Level, TargetFilter, Trace, TraceEvent,
    event::{Mapper, default_mapper, parse_debug_field, parse_str_field},
};

#[cfg(feature = "check")]
use crate::{Matched, Rejected};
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
        Guard { trace, _guard: guard }
    }
}

impl fmt::Debug for Layer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Layer").field("target", &self.target).field("trace", &self.trace).finish()
    }
}

/// Active thread-scoped `tracing` capture guard. Dropping it restores the previous subscriber.
pub struct Guard {
    trace: Trace,
    _guard: DefaultGuard,
}

impl fmt::Debug for Guard {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Guard").field("trace", &self.trace).finish()
    }
}

impl Guard {
    /// The [`Trace`] being collected.
    pub fn trace(&self) -> &Trace {
        &self.trace
    }

    /// Consumes the guard, restoring the previous subscriber, and returns the recorded [`Trace`].
    pub fn into_trace(self) -> Trace {
        self.trace
    }

    /// Checks the collected trace against `model` of `spec` (or its only model).
    #[cfg(feature = "check")]
    pub fn check(&self, spec: impl AsRef<Path>, model: Option<&str>) -> Result<Matched, Rejected> {
        self.trace.check(spec, model)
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

/// Runs `f` with `tracing` events targeting `"spock"` / `"spock::*"` captured into `trace`.
pub fn with_capture<R>(trace: Trace, f: impl FnOnce() -> R) -> R {
    let _guard = capture_to(trace);
    f()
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
        if let Some(num) = Number::from_f64(value) {
            self.fields.insert(field.name().to_owned(), Value::Number(num));
        }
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

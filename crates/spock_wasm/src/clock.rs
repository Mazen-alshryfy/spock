//! How long a check takes, by the host's clock (RFD0011). The engine has no clock in wasm,
//! where reading std's panics, and reports every check as taking no time. JavaScript's
//! `performance.now()` is a clock the module can read, which a host advances while code runs
//! or doesn't: browsers and node do, and Cloudflare's Workers don't, so that code can't time
//! what it shares a machine with, and there a check still takes no time. Natively the
//! engine's clock runs, and its time stands.

use std::time::Duration;

/// When some work started, by the host's clock, if the module can read it.
pub struct Started(Option<f64>);

impl Started {
    pub fn now() -> Started {
        Started(host::now())
    }

    /// The time since, or `engine`, the engine's time for the work, where the module can't
    /// read the host's clock: natively, and in a host without `performance`.
    pub fn elapsed_or(self, engine: Duration) -> Duration {
        let (Some(then), Some(now)) = (self.0, host::now()) else {
            return engine;
        };
        // Milliseconds, which never go back. `max` makes a NaN 0.
        Duration::try_from_secs_f64((now - then).max(0.0) / 1000.0).unwrap_or(engine)
    }
}

#[cfg(all(target_family = "wasm", target_os = "unknown"))]
mod host {
    use wasm_bindgen::prelude::*;

    #[wasm_bindgen]
    extern "C" {
        /// JavaScript's `Performance`.
        type Performance;

        /// The global `performance`, or none in a host without one. Browsers, Workers, node,
        /// Deno and Bun have it.
        #[wasm_bindgen(thread_local_v2, js_name = performance)]
        static PERFORMANCE: Option<Performance>;

        /// Milliseconds since the host's origin of time.
        #[wasm_bindgen(method)]
        fn now(this: &Performance) -> f64;
    }

    /// Milliseconds by the host's clock.
    pub fn now() -> Option<f64> {
        PERFORMANCE.with(|performance| performance.as_ref().map(Performance::now))
    }
}

#[cfg(not(all(target_family = "wasm", target_os = "unknown")))]
mod host {
    /// None: natively, the engine's clock runs.
    pub fn now() -> Option<f64> {
        None
    }
}

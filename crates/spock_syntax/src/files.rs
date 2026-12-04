//! Reading `.spock` files referenced by `use` and when rendering diagnostics.

/// Reads `.spock` files by path: used by `spock_types` for `use` items and by `spock_report`
/// when rendering diagnostics or runtime spans in used files.
pub trait Files {
    fn read(&self, path: &str) -> Result<String, String>;
}

/// Reads `.spock` files from the local filesystem on native targets; on `wasm32`, reports
/// that the wasm build checks only the file it is given.
#[derive(Clone, Copy, Debug, Default)]
pub struct Disk;

impl Files for Disk {
    fn read(&self, path: &str) -> Result<String, String> {
        #[cfg(not(target_arch = "wasm32"))]
        {
            std::fs::read_to_string(path).map_err(|e| e.to_string())
        }
        #[cfg(target_arch = "wasm32")]
        {
            let _ = path;
            Err("the wasm build checks only the file it is given".into())
        }
    }
}

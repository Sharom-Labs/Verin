//! Where the cache lives and how it behaves: from the environment by
//! default, or given explicitly (tests use a temporary directory and a
//! fake clock).

use std::path::PathBuf;
use std::time::Duration;

use crate::clock::WallClock;

/// The default size limit: 1 GB.
pub const DEFAULT_SIZE_LIMIT: u64 = 1_000_000_000;

/// Results that took less than this are not written (reading a stored
/// result back costs more than recomputing a quick one).
pub const DEFAULT_MINIMUM_WORK: Duration = Duration::from_secs(1);

/// Turns the cache off (`off`) or leaves it on (`on`, the default).
pub const CACHE_VARIABLE: &str = "CEDAR_CACHE";

/// Replaces the platform cache folder.
pub const DIRECTORY_VARIABLE: &str = "CEDAR_CACHE_DIRECTORY";

#[derive(Clone, Debug)]
pub struct CacheConfig {
    /// The cache folder; entries go in a versioned directory below it.
    pub directory: PathBuf,
    /// Least recently used entries are evicted above this many bytes.
    pub size_limit: u64,
    /// Results that took less (on the run's clock) are not written.
    pub minimum_work: Duration,
    pub clock: WallClock,
    /// Replaces the source stamp compiled into the build (see
    /// [`BuildIdentity`](crate::BuildIdentity)); `None` uses the compiled one.
    pub source_stamp: Option<String>,
}

impl CacheConfig {
    /// A configuration with the defaults, in `directory`.
    pub fn in_directory(directory: impl Into<PathBuf>) -> CacheConfig {
        CacheConfig {
            directory: directory.into(),
            size_limit: DEFAULT_SIZE_LIMIT,
            minimum_work: DEFAULT_MINIMUM_WORK,
            clock: WallClock::System,
            source_stamp: None,
        }
    }

    /// The configuration the environment asks for, or why the cache is off
    /// or unusable. `CEDAR_CACHE=off` turns it off; any value other than
    /// `on` or `off` is refused (a misspelling never silently works).
    pub fn from_environment() -> Result<CacheConfig, Refusal> {
        match std::env::var(CACHE_VARIABLE) {
            Err(_) => {}
            Ok(value) if value == "on" => {}
            Ok(value) if value == "off" => {
                return Err(Refusal::Off(format!(
                    "turned off by the environment variable {CACHE_VARIABLE}=off"
                )));
            }
            Ok(value) => {
                return Err(Refusal::Unusable(format!(
                    "the environment variable {CACHE_VARIABLE} is '{value}'; it must be 'on' or 'off'"
                )));
            }
        }
        let directory = match std::env::var_os(DIRECTORY_VARIABLE) {
            Some(directory) if !directory.is_empty() => PathBuf::from(directory),
            _ => platform_folder().ok_or_else(|| {
                Refusal::Unusable(format!(
                    "this platform has no cache folder; set {DIRECTORY_VARIABLE}"
                ))
            })?,
        };
        Ok(CacheConfig::in_directory(directory))
    }
}

/// Why there is no configuration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The user turned the cache off.
    Off(String),
    /// The cache cannot be used here.
    Unusable(String),
}

/// The platform cache folder: `~/Library/Caches/cedar` on macOS,
/// `$XDG_CACHE_HOME/cedar` or `~/.cache/cedar` elsewhere on Unix, and
/// `%LOCALAPPDATA%\cedar` on Windows.
pub fn platform_folder() -> Option<PathBuf> {
    let variable = |name: &str| std::env::var_os(name).filter(|value| !value.is_empty());
    if cfg!(windows) {
        return variable("LOCALAPPDATA").map(|base| PathBuf::from(base).join("cedar"));
    }
    if cfg!(target_family = "wasm") {
        return None;
    }
    if cfg!(target_os = "macos") {
        return variable("HOME").map(|home| PathBuf::from(home).join("Library/Caches/cedar"));
    }
    variable("XDG_CACHE_HOME")
        .map(PathBuf::from)
        .or_else(|| variable("HOME").map(|home| PathBuf::from(home).join(".cache")))
        .map(|base| base.join("cedar"))
}

//! The runner's command-line options.

use std::path::PathBuf;

use crate::baselines::UpdateMode;
use crate::measurement::Tier;

pub const USAGE: &str = "\
usage: verin-test-runner [options]

  --tier regular|slow      which tier to run (default regular)
  --changed BASE           only crates changed since the merge base with BASE,
                           plus their dependents
  --package NAME, -p NAME  only this crate (repeatable)
  --workers N              test processes at once (default: all cores)
  --baselines MODE         auto (rolling on main, new tests elsewhere),
                           rolling, restart (replace baselines with this run),
                           new (fill missing metrics), or never (default auto)
  --baselines-file PATH    read and write baselines here instead of the shared
                           file (for experiments that must not move it)
  --fail-on-regression     regressions fail the run, not only flag it
  --report PATH            JSON report (default target/test-runner/report.json)
  --timeout SECONDS        kill a test silent this long (default 60; slow 600)
";

/// Parsed command-line options.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Options {
    pub tier: Tier,
    pub changed_since: Option<String>,
    pub packages: Vec<String>,
    pub workers: Option<usize>,
    /// `None` means automatic (by branch).
    pub baselines: Option<UpdateMode>,
    /// `None`: the machine's shared file in the git common directory.
    pub baselines_file: Option<PathBuf>,
    pub fail_on_regression: bool,
    pub report: Option<PathBuf>,
    /// `None`: 60 s for the regular tier, 600 s for slower tiers.
    pub timeout_seconds: Option<u64>,
}

impl Options {
    pub fn parse(arguments: impl IntoIterator<Item = String>) -> Result<Options, String> {
        let mut options = Options {
            tier: Tier::Regular,
            changed_since: None,
            packages: Vec::new(),
            workers: None,
            baselines: None,
            baselines_file: None,
            fail_on_regression: false,
            report: None,
            timeout_seconds: None,
        };
        let mut arguments = arguments.into_iter();
        while let Some(argument) = arguments.next() {
            let mut value = || {
                arguments
                    .next()
                    .ok_or_else(|| format!("{argument} needs a value"))
            };
            match argument.as_str() {
                "--tier" => {
                    options.tier = match value()?.as_str() {
                        "regular" => Tier::Regular,
                        "slow" => Tier::Slow,
                        other => {
                            return Err(format!(
                                "unknown tier {other:?} (expected regular or slow)"
                            ));
                        }
                    }
                }
                "--changed" => options.changed_since = Some(value()?),
                "--package" | "-p" => options.packages.push(value()?),
                "--workers" => {
                    let text = value()?;
                    let workers = text
                        .parse()
                        .map_err(|_| format!("--workers expects a number, not {text:?}"))?;
                    options.workers = Some(workers);
                }
                "--baselines" => {
                    options.baselines = match value()?.as_str() {
                        "auto" => None,
                        "rolling" => Some(UpdateMode::Rolling),
                        "restart" => Some(UpdateMode::Restart),
                        "new" => Some(UpdateMode::NewTestsOnly),
                        "never" => Some(UpdateMode::Never),
                        other => return Err(format!("unknown baselines mode {other:?}")),
                    }
                }
                "--baselines-file" => options.baselines_file = Some(PathBuf::from(value()?)),
                "--fail-on-regression" => options.fail_on_regression = true,
                "--report" => options.report = Some(PathBuf::from(value()?)),
                "--timeout" => {
                    let text = value()?;
                    let seconds = text
                        .parse()
                        .map_err(|_| format!("--timeout expects seconds, not {text:?}"))?;
                    options.timeout_seconds = Some(seconds);
                }
                "--help" | "-h" => return Err(String::new()),
                other => return Err(format!("unknown option {other:?}")),
            }
        }
        Ok(options)
    }
}

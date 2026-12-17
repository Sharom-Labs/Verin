//! The command-line options of `cedar-benchmarks` (`just bench`).

use std::path::PathBuf;

use cedar_test_runner::baselines::UpdateMode;

pub const USAGE: &str = "\
usage: cedar-benchmarks [options]

  --compare COMMIT    paired A/B: build COMMIT's engine with this checkout's
                      harness and programs, then alternate processes of the
                      two builds (COMMIT = HEAD on a clean tree is an A/A run)
  --threads N         threads per workload (default: engine default)
  --only TEXT         only workloads whose id contains TEXT (repeatable)
  --rounds N          processes per build (default 3; with --compare 5)
  --repeats N         measured runs per process, each in a fresh workspace,
                      after one unmeasured warm-up run (default 9)
  --baselines MODE    auto (rolling on main, new workloads elsewhere),
                      rolling, new, or never (default auto)
  --result PATH       also write the JSON result here
";

/// Parsed options.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Options {
    pub compare: Option<String>,
    pub only: Vec<String>,
    pub threads: Option<usize>,
    pub rounds: Option<usize>,
    pub repeats: usize,
    /// `None`: automatic, by branch.
    pub baselines: Option<UpdateMode>,
    pub result: Option<PathBuf>,
}

impl Options {
    pub fn parse(arguments: impl IntoIterator<Item = String>) -> Result<Options, String> {
        let mut options = Options {
            compare: None,
            only: Vec::new(),
            threads: None,
            rounds: None,
            repeats: 9,
            baselines: None,
            result: None,
        };
        let mut arguments = arguments.into_iter();
        while let Some(argument) = arguments.next() {
            let mut value = || {
                arguments
                    .next()
                    .ok_or_else(|| format!("{argument} needs a value"))
            };
            let count = |text: String| -> Result<usize, String> {
                text.parse::<usize>()
                    .ok()
                    .filter(|&n| n > 0)
                    .ok_or_else(|| format!("{text:?} is not a positive whole number"))
            };
            match argument.as_str() {
                "--compare" => options.compare = Some(value()?),
                "--threads" => options.threads = Some(count(value()?)?),
                "--only" => options.only.push(value()?),
                "--rounds" => options.rounds = Some(count(value()?)?),
                "--repeats" => options.repeats = count(value()?)?,
                "--baselines" => {
                    options.baselines = match value()?.as_str() {
                        "auto" => None,
                        "rolling" => Some(UpdateMode::Rolling),
                        "new" => Some(UpdateMode::NewTestsOnly),
                        "never" => Some(UpdateMode::Never),
                        other => {
                            return Err(format!(
                                "unknown baselines mode {other:?}; choose auto, rolling, new, or never"
                            ));
                        }
                    }
                }
                "--result" => options.result = Some(PathBuf::from(value()?)),
                "--help" | "-h" => return Err(String::new()),
                other => return Err(format!("unknown option {other:?}")),
            }
        }
        Ok(options)
    }

    /// Processes per build.
    pub fn rounds(&self) -> usize {
        self.rounds
            .unwrap_or(if self.compare.is_some() { 5 } else { 3 })
    }

    /// Whether workload `id` is selected.
    pub fn selects(&self, id: &str) -> bool {
        self.only.is_empty() || self.only.iter().any(|text| id.contains(text.as_str()))
    }
}

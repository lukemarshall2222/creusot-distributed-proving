//! The event traces of a simulated run, for `ci/trace-validation`
//! (R1.5 criterion 10).
//!
//! With `DP_TRACES=DIR`, a run writes the complete trace of every start of
//! every component, and they go to a directory of their own below `DIR`. Of
//! the many runs of one test, the first ones and then every fiftieth are
//! kept. Without it, the components keep their last steps in memory.

use std::{collections::BTreeMap, path::PathBuf, sync::Mutex};

use dp_shell::trace::{Retention, TraceWriter};
use dp_testkit::sim::{Node, SimEnv, World};

/// The runs of one test that are kept: so many at its start.
const FIRST: usize = 2;
const EVERY: usize = 50;

#[derive(Default)]
pub struct Run {
    /// Where they are kept on this machine, if they are.
    dir: Option<PathBuf>,
    /// The trace files in the simulated stores, with the number of the start.
    files: Vec<(Node, PathBuf)>,
    starts: BTreeMap<String, usize>,
    pub unmodelled: Vec<String>,
}

impl Run {
    /// The next run of the test that calls this, if it writes traces: the
    /// test needs them (`wanted`), or they are kept. Those of a test that
    /// runs for its traces are kept `always`.
    pub fn begin(wanted: bool, always: bool) -> Option<Run> {
        let dir = Run::kept(always);
        (wanted || dir.is_some()).then(|| Run { dir, ..Run::default() })
    }

    fn kept(always: bool) -> Option<PathBuf> {
        static RUNS: Mutex<BTreeMap<String, usize>> = Mutex::new(BTreeMap::new());
        let dir = PathBuf::from(std::env::var_os("DP_TRACES")?);
        let test = std::thread::current().name().unwrap_or("main").replace("::", "-");
        let mut runs = RUNS.lock().unwrap_or_else(|e| e.into_inner());
        let count = runs.entry(test.clone()).or_default();
        let run = *count;
        *count += 1;
        (always || run < FIRST || run % EVERY == 0).then(|| dir.join(format!("{test}-{run}")))
    }

    /// Every trace of the run, by the name of its file.
    pub fn all(&self, world: &World) -> BTreeMap<PathBuf, Vec<u8>> {
        let read = |(node, path): &(Node, PathBuf)| {
            (path.clone(), world.files.get(&(*node, path.clone())).cloned().unwrap_or_default())
        };
        self.files.iter().map(read).collect()
    }

    /// The trace file of the next start of a component: its name says the
    /// component and the number of the start.
    pub fn path(&mut self, node: Node, component: &str) -> PathBuf {
        let start = self.starts.entry(component.to_string()).or_default();
        *start += 1;
        let path = PathBuf::from(format!("{}.{start}.trace", component.replace(' ', "-")));
        self.files.push((node, path.clone()));
        path
    }

    /// Writes the traces to the run's directory on this machine, if it has one.
    pub fn save(&self, world: &World) {
        let Some(dir) = &self.dir else { return };
        std::fs::create_dir_all(dir).expect("the trace directory can be made");
        for (path, trace) in self.all(world) {
            std::fs::write(dir.join(path), trace).expect("a trace can be written");
        }
        let mut unmodelled = self.unmodelled.clone();
        if !world.forging.is_empty() || !world.import_liars.is_empty() || !world.lies.is_empty() {
            unmodelled.push("a node changes the Results that it sends".to_string());
        }
        if !unmodelled.is_empty() {
            std::fs::write(dir.join("unmodelled"), unmodelled.join("\n") + "\n").expect("a note can be written");
        }
    }
}

/// The trace writer of a component that starts.
pub fn writer(env: &mut SimEnv, component: &str, run: Option<&mut Run>) -> TraceWriter {
    match run {
        Some(run) => {
            let path = run.path(env.node, component);
            TraceWriter::to_file(env, component, path, Retention::Complete).expect("a simulated file can be written")
        }
        None => TraceWriter::in_memory(component, 200),
    }
}

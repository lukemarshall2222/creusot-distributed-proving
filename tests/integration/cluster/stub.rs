//! A stand-in for Alt-Ergo that the tests of time limits, cancellation and
//! faults use: on most Goals it is Alt-Ergo, on a Goal with one of the
//! numbers below it does what a solver should not do. The Lock_File and the
//! PATH of the test make it the pinned Alt-Ergo of its project.

use super::*;
use std::{
    collections::BTreeMap,
    os::unix::fs::PermissionsExt,
    sync::{
        atomic::{AtomicBool, Ordering},
        Arc, Mutex,
    },
    time::Instant,
};

/// The numbers are long, because why3find's Calibration has many short ones.
/// A Goal with this number is never answered: the solver ignores every
/// signal that can be ignored, and so do the two processes that it starts.
pub const STUBBORN: &str = "27182818284";
/// A Goal with this number is answered after a while.
pub const SLOW: &str = "31415926535";
pub const SLOW_SECONDS: u64 = 3;

pub struct Stub {
    /// One line for each process of a run: the kind of the run and the pid.
    log: PathBuf,
    /// The processes that are left end with this value.
    mine: bool,
}

/// A test that fails leaves no stubborn process behind.
impl Drop for Stub {
    fn drop(&mut self) {
        if self.mine {
            for pid in self.alive() {
                let _ = Command::new("/bin/kill").args(["-9", &pid.to_string()]).status();
            }
        }
    }
}

/// Puts the stand-in into the project, and a Lock_File that pins it where
/// `e` pins Alt-Ergo. Returns the environment with that Lock_File. Z3 has a
/// stand-in as well, which is Z3 but for the Goals that Alt-Ergo never
/// answers: those it answers a second later, when Alt-Ergo runs. A slow Goal
/// takes it two seconds longer than Alt-Ergo: the Workers do not offer Z3, so
/// its Job ends as a run at home, beside that of Alt-Ergo on a Worker, and
/// the test has to know which of them ends first.
pub fn stub(e: &Env, s: &Setup) -> (Env, Stub) {
    let bin = s.dir.join("stand-in");
    fs::create_dir_all(&bin).unwrap();
    let log = s.dir.join("stand-in.log");
    let mut lock = fs::read_to_string(&e.lock).unwrap();
    let mut pin = |program: &str, script: &dyn Fn(String) -> String| {
        let real = dp_shell::solver::find_executable(program).unwrap_or_else(|_| panic!("{program} is on PATH"));
        let pinned = dp_formats::hash::sha256(&fs::read(&real).unwrap()).to_hex();
        assert!(lock.contains(&pinned), "the Lock_File does not pin the {program} on PATH");
        let script = script(real.display().to_string());
        lock = lock.replace(&pinned, &dp_formats::hash::sha256(script.as_bytes()).to_hex());
        fs::write(bin.join(program), script).unwrap();
        fs::set_permissions(bin.join(program), fs::Permissions::from_mode(0o755)).unwrap();
    };
    let log_name = log.display().to_string();
    // STUB_WORK makes a machine slow: every run does that many steps of work
    // more. Why3 measures the processor time of the process itself, so it
    // does not wait, and no child does the work.
    pin("alt-ergo", &|real| {
        format!(
            r#"#!/bin/bash
for last; do :; done
echo "$$ $*" >> '{log_name}.commands'
if grep -q -e {STUBBORN} -- "$last" 2>/dev/null; then
  trap '' TERM INT HUP QUIT PIPE
  echo "stubborn $$" >> '{log_name}'
  (
    (/bin/sh -c 'echo "child $PPID"' >> '{log_name}'; while :; do /bin/sleep 1; done) &
    echo "child $!" >> '{log_name}'
    while :; do /bin/sleep 1; done
  ) &
  echo "child $!" >> '{log_name}'
  while :; do /bin/sleep 1; done
fi
if grep -q -e {SLOW} -- "$last" 2>/dev/null; then
  echo "slow $$" >> '{log_name}'
  /bin/sleep {SLOW_SECONDS}
else
  echo "plain $$" >> '{log_name}'
fi
i=0
while [ "$i" -lt "${{STUB_WORK:-0}}" ]; do i=$((i + 1)); done
exec '{real}' "$@"
"#
        )
    });
    pin("z3", &|real| {
        format!(
            r#"#!/bin/sh
for last; do :; done
echo "$$ $*" >> '{log_name}.commands'
echo "z3 $$" >> '{log_name}'
if grep -q -e {STUBBORN} -- "$last" 2>/dev/null; then /bin/sleep 1; fi
if grep -q -e {SLOW} -- "$last" 2>/dev/null; then
  echo "z3-slow $$" >> '{log_name}'
  /bin/sleep $(({SLOW_SECONDS} + 2))
fi
exec '{real}' "$@"
"#
        )
    });
    let path = s.dir.join("lock.toml");
    fs::write(&path, lock).unwrap();
    let path_var = format!("{}:{}", bin.display(), e.path);
    (Env { lock: path, path: path_var, ..e.clone() }, Stub { log, mine: true })
}

impl Stub {
    /// The processes of the runs so far: the kind of the run and the pid.
    pub fn processes(&self) -> Vec<(String, u32)> {
        let log = fs::read_to_string(&self.log).unwrap_or_default();
        let entry = |line: &str| {
            let (kind, pid) = line.split_once(' ')?;
            Some((kind.to_string(), pid.trim().parse().ok()?))
        };
        log.lines().filter_map(entry).collect()
    }

    pub fn runs(&self, kind: &str) -> usize {
        self.processes().iter().filter(|(k, _)| k == kind).count()
    }

    /// The time limits in seconds that the runs of a kind were started with,
    /// in their order: what the command line says. Z3 takes whole seconds.
    pub fn limits(&self, kind: &str) -> Vec<f64> {
        let commands = fs::read_to_string(self.log.with_extension("log.commands")).unwrap_or_default();
        let limit = |pid: u32| {
            let line = commands.lines().find(|l| l.split(' ').next() == Some(&pid.to_string())).expect("the command line of a run");
            let option = if kind.starts_with("z3") { "-T:" } else { "--timelimit " };
            line.split(option).nth(1).and_then(|l| l.split(' ').next()).and_then(|l| l.parse().ok()).expect("a time limit")
        };
        self.processes().into_iter().filter(|(k, _)| k == kind).map(|(_, pid)| limit(pid)).collect()
    }

    /// Those of the processes that never end by themselves and are there.
    pub fn alive(&self) -> Vec<u32> {
        self.processes().into_iter().filter(|(k, _)| k == "stubborn" || k == "child").map(|(_, pid)| pid).filter(|p| alive(*p)).collect()
    }

    /// Notes when each stubborn process is first and last seen alive.
    pub fn watch(&self) -> Watch {
        let seen: Arc<Mutex<BTreeMap<u32, (Instant, Instant)>>> = Arc::default();
        let stop = Arc::new(AtomicBool::new(false));
        let stub = Stub { log: self.log.clone(), mine: false };
        let thread = {
            let (seen, stop) = (Arc::clone(&seen), Arc::clone(&stop));
            thread::spawn(move || {
                while !stop.load(Ordering::SeqCst) {
                    for pid in stub.alive() {
                        let now = Instant::now();
                        seen.lock().unwrap().entry(pid).or_insert((now, now)).1 = now;
                    }
                    thread::sleep(Duration::from_millis(20));
                }
            })
        };
        Watch { seen, stop, thread: Some(thread) }
    }
}

pub struct Watch {
    seen: Arc<Mutex<BTreeMap<u32, (Instant, Instant)>>>,
    stop: Arc<AtomicBool>,
    thread: Option<thread::JoinHandle<()>>,
}

impl Watch {
    /// The first and the last time at which each process was seen.
    pub fn end(mut self) -> Vec<(Instant, Instant)> {
        self.stop.store(true, Ordering::SeqCst);
        self.thread.take().unwrap().join().unwrap();
        let seen = self.seen.lock().unwrap();
        seen.values().copied().collect()
    }
}

/// The process is there, is no zombie and is a run of the stand-in: its
/// number could have gone to another program.
fn alive(pid: u32) -> bool {
    let out = Command::new("/bin/ps").args(["-o", "stat=,command=", "-p", &pid.to_string()]).output().expect("ps");
    let line = String::from_utf8_lossy(&out.stdout).trim().to_string();
    !line.starts_with('Z') && line.contains("stand-in")
}

/// Waits until the condition holds, for a while.
pub fn wait_until(what: &str, mut holds: impl FnMut() -> bool) {
    for _ in 0..400 {
        if holds() {
            return;
        }
        thread::sleep(Duration::from_millis(50));
    }
    panic!("not within 20 s: {what}");
}

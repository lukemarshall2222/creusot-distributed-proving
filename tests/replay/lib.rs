//! What the replay tests share: a project, a Session on it, a replay of
//! it, and edits of its proof file. The tests are the `[[test]]` targets
//! of this package: `main.rs` replays what honest Sessions wrote, and
//! `tamper/main.rs` what was changed afterwards.
//!
//! They need the development shell and the workspace executables
//! (`cargo build --workspace`).

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

use dp_formats::proofjson::DpEntry;
use serde_json::Value;

pub const ARITH: &str = r#"module Arith
  use int.Int

  goal Easy: forall x y: int. x + y = y + x

  goal Mixed: (forall x: int. x + 0 = x) /\ (forall x: int. x * x > x)

  goal Wrong: forall x: int. x * x > x
end
"#;

pub struct Env {
    pub why3find: PathBuf,
    pub lock: String,
    pub frontend: PathBuf,
    pub replay: PathBuf,
}

pub fn env() -> Option<Env> {
    let bin = std::env::current_exe().ok()?.ancestors().find(|p| p.ends_with("debug"))?.to_path_buf();
    let frontend = bin.join("dp-frontend");
    match (std::env::var_os("DP_WHY3FIND"), std::env::var_os("DP_LOCK")) {
        (Some(w), Some(l)) if frontend.exists() && bin.join("dp-replay").exists() => {
            Some(Env { why3find: w.into(), lock: fs::read_to_string(l).unwrap(), replay: bin.join("dp-replay"), frontend })
        }
        _ => {
            assert!(std::env::var_os("DP_REQUIRE_TOOLS").is_none(), "development shell or dp-frontend missing");
            eprintln!("development shell or dp-frontend missing: replay test skipped");
            None
        }
    }
}

pub fn project(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dp-replay-test-{}-{name}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("arith.mlw"), ARITH).unwrap();
    fs::write(
        dir.join("why3find.json"),
        r#"{ "fast": 0.2, "time": 1.0, "depth": 4, "packages": [], "provers": [ "alt-ergo" ], "tactics": [ "split_vc" ], "drivers": [], "warnoff": [] }"#,
    )
    .unwrap();
    dir
}

pub fn tool(e: &Env, program: &Path, dir: &Path, lock: &str, args: &[&str]) -> Output {
    let lock_path = dir.join("lock.toml");
    fs::write(&lock_path, lock).unwrap();
    let out = Command::new(program)
        .args(args)
        .current_dir(dir)
        .env("DP_WHY3FIND", &e.why3find)
        .env("DP_LOCK", &lock_path)
        .output()
        .unwrap();
    fs::remove_file(lock_path).unwrap();
    out
}

/// A Session: proves, and writes the proof file with its `dp` members.
pub fn prove(e: &Env, dir: &Path) {
    let out = tool(e, &e.frontend, dir, &e.lock, &["prove", "-f", "arith.mlw"]);
    assert!(String::from_utf8_lossy(&out.stderr).contains("proved-standalone Verdicts"), "{out:?}");
}

/// Replay: the exit status and the report.
pub fn replay(e: &Env, dir: &Path, lock: &str) -> (Option<i32>, String) {
    let out = tool(e, &e.replay, dir, lock, &["arith.mlw"]);
    (out.status.code(), String::from_utf8_lossy(&out.stdout).into_owned())
}

pub fn proof_path(dir: &Path) -> PathBuf {
    dir.join("why3find.proofs/arith.json")
}

pub fn edit(dir: &Path, change: impl FnOnce(&mut Value)) {
    let mut file: Value = serde_json::from_str(&fs::read_to_string(proof_path(dir)).unwrap()).unwrap();
    change(&mut file);
    fs::write(proof_path(dir), serde_json::to_string_pretty(&file).unwrap()).unwrap();
}

pub fn member(node: &Value) -> DpEntry {
    DpEntry::from_member(node["dp"].as_str().unwrap(), 1 << 20).unwrap()
}


pub fn certified_session(e: &Env, name: &str) -> Option<(PathBuf, String)> {
    if std::env::var_os("DP_ETHOS").is_none() || std::env::var_os("DP_CPC_SIGNATURE").is_none() {
        assert!(std::env::var_os("DP_REQUIRE_TOOLS").is_none(), "DP_ETHOS or DP_CPC_SIGNATURE is not set");
        return None;
    }
    // Alt-Ergo is not an Unpatched_Solver here, so its proofs need
    // certificates; cvc5 is in the project as the proof producer.
    let start = e.lock.find("name = \"alt-ergo\"").unwrap();
    let kind = start + e.lock[start..].find("unpatched-solver").unwrap();
    let lock = format!("{}sharing-solver{}", &e.lock[..kind], &e.lock[kind + "unpatched-solver".len()..]);
    let dir = project(name);
    fs::write(
        dir.join("why3find.json"),
        r#"{ "fast": 0.2, "time": 1.0, "depth": 4, "packages": [], "provers": [ "alt-ergo", "cvc5" ], "tactics": [ "split_vc" ], "drivers": [], "warnoff": [] }"#,
    )
    .unwrap();
    fs::write(dir.join("dp.toml"), "[certification]\nenabled = true\n").unwrap();
    let out = tool(e, &e.frontend, &dir, &lock, &["prove", "-f", "arith.mlw"]);
    assert!(String::from_utf8_lossy(&out.stderr).contains("certified Verdicts"), "{out:?}");
    Some((dir, lock))
}

/// A project whose Alt-Ergo is a stand-in that this test controls, and a
/// Session on it. The stand-in is Alt-Ergo itself, except on the Goal
/// `Easy`, where it does what the file `alt-ergo.mode` beside it says:
/// `invalid`, `unknown`, `slow`, or anything else for Alt-Ergo's own
/// answer. Its bytes stay the same, so the Lock_File that pins it as the
/// Unpatched_Solver Alt-Ergo holds for the Session and for every replay.
///
/// None of the pinned Drivers reads an answer as Invalid, so the Driver
/// here is the pinned one of Alt-Ergo with the pattern for Invalid that
/// Why3's Driver of older Alt-Ergo versions has.
pub struct StandIn {
    pub dir: PathBuf,
    bin: PathBuf,
    why3_conf: PathBuf,
    lock: String,
}

pub const MARKED: &str = r#"module Arith
  use int.Int

  goal Easy: forall x y: int. x + y + 271828 = y + x + 271828

  goal Plain: forall x: int. x + 1 > x

  goal Wrong: forall x: int. x * x > x
end
"#;

fn on_path(program: &str) -> Option<PathBuf> {
    std::env::split_paths(&std::env::var_os("PATH")?).map(|d| d.join(program)).find(|p| p.is_file())
}

pub fn stand_in_session(e: &Env, name: &str) -> Option<StandIn> {
    use std::os::unix::fs::PermissionsExt;
    let home = std::env::var_os("DP_CREUSOT_HOME").map(PathBuf::from);
    let datadir = Command::new("why3").arg("--print-datadir").output().ok().filter(|o| o.status.success());
    let (Some(home), Some(datadir)) = (home, datadir) else {
        assert!(std::env::var_os("DP_REQUIRE_TOOLS").is_none(), "DP_CREUSOT_HOME is not set, or why3 is not on PATH");
        return None;
    };
    let datadir = PathBuf::from(String::from_utf8(datadir.stdout).unwrap().trim());
    let dir = project(name);
    fs::write(dir.join("arith.mlw"), MARKED).unwrap();
    let real = fs::canonicalize(on_path("alt-ergo").expect("alt-ergo on PATH")).unwrap();
    let bin = dir.join("stand-in");
    fs::create_dir_all(&bin).unwrap();
    let script = format!(
        "#!/bin/sh\nfor last; do :; done\nif grep -q 271828 \"$last\" 2>/dev/null; then\n  \
         case \"$(cat \"$0.mode\" 2>/dev/null)\" in\n    \
         invalid) echo '; File \"goal\", line 1, characters 1-2: Invalid'; exit 0;;\n    \
         unknown) echo \"; File \\\"goal\\\", line 1, characters 1-2: I don't know\"; exit 0;;\n    \
         slow) sleep 600; exit 0;;\n  esac\nfi\nexec '{}' \"$@\"\n",
        real.display()
    );
    fs::write(bin.join("alt-ergo"), &script).unwrap();
    fs::set_permissions(bin.join("alt-ergo"), fs::Permissions::from_mode(0o755)).unwrap();
    let driver = dir.join("invalid.drv");
    fs::write(
        &driver,
        format!(
            "import \"{}\"\ninvalid \"^; File \\\".*\\\", line [0-9]+, characters [0-9]+-[0-9]+: ?Invalid\"\n",
            datadir.join("drivers/alt_ergo_26.drv").display()
        ),
    )
    .unwrap();
    let conf = fs::read_to_string(home.join("creusot_why3.conf")).unwrap();
    assert!(conf.contains("driver = \"alt_ergo_26\""), "{conf}");
    let why3_conf = dir.join("why3.conf");
    fs::write(&why3_conf, conf.replacen("driver = \"alt_ergo_26\"", &format!("driver = \"{}\"", driver.display()), 1))
        .unwrap();
    let pinned = dp_formats::hash::sha256(&fs::read(&real).unwrap()).to_hex();
    assert!(e.lock.contains(&pinned), "the Lock_File does not pin the Alt-Ergo on PATH");
    let lock = e.lock.replace(&pinned, &dp_formats::hash::sha256(script.as_bytes()).to_hex());
    let s = StandIn { dir, bin, why3_conf, lock };
    let out = s.run(e, &e.frontend, "real", &["prove", "--no-autodetect", "--no-autoload", "-f", "arith.mlw"]);
    assert!(String::from_utf8_lossy(&out.stderr).contains("2 proved-standalone Verdicts"), "{out:?}");
    Some(s)
}

impl StandIn {
    fn run(&self, e: &Env, program: &Path, mode: &str, args: &[&str]) -> Output {
        fs::write(self.bin.join("alt-ergo.mode"), mode).unwrap();
        let lock_path = self.dir.join("lock.toml");
        fs::write(&lock_path, &self.lock).unwrap();
        let out = Command::new(program)
            .args(args)
            .current_dir(&self.dir)
            .env("PATH", format!("{}:{}", self.bin.display(), std::env::var("PATH").unwrap()))
            .env("WHY3CONFIG", &self.why3_conf)
            .env("DP_WHY3FIND", &e.why3find)
            .env("DP_LOCK", &lock_path)
            .env("DP_REPLAY_REPORT", self.dir.join("replay.json"))
            .output()
            .unwrap();
        fs::remove_file(lock_path).unwrap();
        out
    }

    /// Replay with the stand-in in `mode`: the exit status, the report,
    /// and the report for programs.
    pub fn replay(&self, e: &Env, mode: &str) -> (Option<i32>, String, Value) {
        let _ = fs::remove_file(self.dir.join("replay.json"));
        let out = self.run(e, &e.replay, mode, &["--no-autodetect", "--no-autoload", "arith.mlw"]);
        let json = fs::read_to_string(self.dir.join("replay.json"))
            .unwrap_or_else(|e| panic!("no report: {e}: {}", String::from_utf8_lossy(&out.stderr)));
        (out.status.code(), String::from_utf8_lossy(&out.stdout).into_owned(), serde_json::from_str(&json).unwrap())
    }
}

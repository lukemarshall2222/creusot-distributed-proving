// Feature: creusot-distributed-proving, Property 34: Exchanged formats parse strictly and print canonically
// P-ID: P7.10.3
//
// RFC 8785 defines the print of a number and of a string as what
// ECMAScript's `JSON.stringify` gives. This test asks an ECMAScript engine:
// it prints doubles and strings with `node` and compares them with the
// printer of `cjson.rs`, byte for byte.
//
// `node` is no pinned tool of this project and is not in the shells of
// the flake, so the test does nothing where there is no `node` (it says
// so), and it does not run in a mutation run, whose score may not depend
// on what a machine has installed. The table of RFC 8785 appendix B in
// the unit tests of `cjson.rs` is the check that runs everywhere.

use std::io::Write;
use std::process::{Command, Stdio};

use dp_formats::cjson::{self, Json};

/// A generator with a fixed start: the test compares the same values on
/// every run.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

const SCRIPT: &str = r#"
const lines = require('fs').readFileSync(0, 'utf8').split('\n').filter(l => l.length > 0);
const out = [];
for (const line of lines) {
  if (line[0] === 'n') {
    const view = new DataView(new ArrayBuffer(8));
    view.setBigUint64(0, BigInt('0x' + line.slice(1)));
    out.push(JSON.stringify(view.getFloat64(0)));
  } else {
    const units = line.slice(1).split(',').filter(u => u.length > 0).map(u => parseInt(u, 16));
    out.push(JSON.stringify(String.fromCharCode(...units)));
  }
}
process.stdout.write(out.join('\n') + '\n');
"#;

#[test]
fn numbers_and_strings_print_as_an_ecmascript_engine_prints_them() {
    if std::env::var_os("DP_MUTANTS").is_some() {
        // A mutation score is the same wherever it is measured.
        return;
    }
    if Command::new("node").arg("--version").output().is_err() {
        eprintln!("no `node` on the path: the comparison with an ECMAScript engine did not run");
        return;
    }
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let mut input = String::new();
    let mut expected = Vec::new();
    // Doubles of every size, and doubles near whole numbers and near the
    // edges of the layouts.
    for i in 0..60_000u64 {
        let value = match i % 4 {
            0 => f64::from_bits(rng.next()),
            1 => (rng.next() % 2_000_000_000) as f64 / 10f64.powi((rng.next() % 12) as i32),
            2 => 10f64.powi((rng.next() % 50) as i32 - 25) * (1.0 + (rng.next() % 3) as f64 * f64::EPSILON),
            _ => f64::from_bits((rng.next() % (1 << 52)) | (0x3ff + rng.next() % 80) << 52) + 0.25,
        };
        let Some(number) = Json::number(value) else { continue };
        input.push_str(&format!("n{:016x}\n", value.to_bits()));
        expected.push(cjson::print(&number));
    }
    // Strings of every plane, without lone surrogates: a Rust string has
    // none.
    for _ in 0..5_000 {
        let text: String = (0..rng.next() % 12)
            .filter_map(|_| {
                let code = match rng.next() % 4 {
                    0 => rng.next() % 0x80,
                    1 => rng.next() % 0x800,
                    2 => rng.next() % 0x1_0000,
                    _ => rng.next() % 0x11_0000,
                };
                char::from_u32(code as u32)
            })
            .collect();
        let units: Vec<String> = text.encode_utf16().map(|u| format!("{u:x}")).collect();
        input.push_str(&format!("s{}\n", units.join(",")));
        expected.push(cjson::print(&Json::string(text)));
    }
    let mut node = Command::new("node")
        .args(["-e", SCRIPT])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("node starts");
    let mut stdin = node.stdin.take().expect("a pipe");
    let writer = std::thread::spawn(move || stdin.write_all(input.as_bytes()));
    let output = node.wait_with_output().expect("node ends");
    writer.join().expect("the writer ends").expect("node reads its input");
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let printed = String::from_utf8(output.stdout).expect("node prints UTF-8");
    let printed: Vec<&str> = printed.lines().collect();
    assert_eq!(printed.len(), expected.len());
    for (i, (ours, theirs)) in expected.iter().zip(&printed).enumerate() {
        assert_eq!(ours, theirs, "value {i}");
    }
    eprintln!("{} values print as node prints them", expected.len());
}

//! `dp-operator`: the operator's tool (R1.7, design decision D-9).
//!
//! Two keys sign what the operator says. The operator signing key signs the
//! Worker registry and the revocations; the commands that use it write a
//! file and need no connection, so the key can stay on a machine without a
//! network. The operator command key signs the commands to a running
//! Coordinator. Both are Ed25519 keys; each kind of signature has its own
//! domain tag.

use std::{io::Write, path::Path, process::ExitCode, time::Duration};

use dp_formats::{
    cluster::{from_hex, to_hex, Message, Operation, Registry, Revocation, SignedCommand, SignedRegistry},
    limits,
    status::StatusReport,
};
use dp_shell::{
    env::{Env, NetEvent, OsEnv},
    store::{read_text, write_secret, Files, OsFiles},
};
use ed25519_dalek::SigningKey;

const USAGE: &str = "usage:
  dp-operator keygen KEY_FILE
      writes a new secret key and prints its verification key; the operator
      signing key and the operator command key are two different keys
with the operator signing key, without a connection:
  dp-operator sign-registry KEY_FILE VERSION WORKER=VERIFICATION_KEY...
      prints the signed Worker registry; of two registries the one with the
      higher VERSION holds
  dp-operator revoke KEY_FILE WORKER VERIFICATION_KEY
      prints the signed revocation of the key that WORKER is registered with
to a running Coordinator:
  dp-operator send HOST:PORT FILE
      sends a signed registry or revocation
  dp-operator drain|register|remove HOST:PORT COMMAND_KEY_FILE SERIAL WORKER
      sends a signed command; SERIAL is larger than that of every command
      before it. A drained Worker gets no new Job until it is registered
      again; a removed one is disconnected, and may connect again
  dp-operator status HOST:PORT [--canonical]
      prints the state of the Cluster as text, or as its canonical value";

fn secret(path: &str) -> Result<SigningKey, String> {
    let text = read_text(&mut OsFiles, Path::new(path)).map_err(|e| format!("{path}: {e}"))?;
    from_hex::<32>(&text).map(|k| SigningKey::from_bytes(&k)).ok_or_else(|| format!("{path}: not 64 hex digits"))
}

fn verification_key(hex: &str) -> Result<[u8; 32], String> {
    from_hex::<32>(hex).ok_or_else(|| format!("{hex}: a verification key is 64 hex digits"))
}

fn print(bytes: &[u8]) -> Result<(), String> {
    std::io::stdout().write_all(bytes).map_err(|e| e.to_string())
}

/// What a file of the operator signing key says, as a message.
fn signed_file(path: &str) -> Result<Message, String> {
    let bytes = OsFiles.read_file(Path::new(path)).map_err(|e| format!("{path}: {e}"))?;
    match SignedRegistry::parse(&bytes, limits::WORKER_REGISTRY) {
        Ok(registry) => Ok(Message::Registry(registry)),
        Err(registry) => match Revocation::parse(&bytes, limits::WORKER_REGISTRY) {
            Ok(revocation) => Ok(Message::Revocation(revocation)),
            Err(revocation) => {
                Err(format!("{path}: neither a signed registry ({registry}) nor a signed revocation ({revocation})"))
            }
        },
    }
}

/// Sends a registry, a revocation or a command, and says what became of it.
fn command(address: &str, message: &Message, what: &str) -> Result<(), String> {
    let answer = request(address, message, |answer| match answer {
        Message::OperatorResult { taken, reason } => Some((taken, reason)),
        _ => None,
    })?;
    match answer {
        (true, _) => {
            println!("taken: {what}");
            Ok(())
        }
        (false, reason) => Err(format!("refused: {reason}")),
    }
}

/// Sends one message to a Coordinator and waits for the answer that `read`
/// takes; a Coordinator says other things to whoever connects as well.
fn request<T>(address: &str, message: &Message, read: impl Fn(Message) -> Option<T>) -> Result<T, String> {
    const WAIT: Duration = Duration::from_secs(10);
    let mut env = OsEnv::new("dp-operator").map_err(|e| e.to_string())?;
    let peer = env.connect(address, WAIT).map_err(|e| format!("{address}: {e}"))?;
    env.send(peer, message);
    let deadline = std::time::Instant::now() + WAIT;
    while std::time::Instant::now() < deadline {
        match env.poll(Duration::from_millis(100)) {
            Some(NetEvent::Message(_, _, answer)) => {
                if let Some(answer) = read(answer) {
                    return Ok(answer);
                }
            }
            Some(NetEvent::Disconnected(_)) => return Err("the Coordinator closed the connection".into()),
            Some(NetEvent::Connected(_)) | None => {}
        }
    }
    Err("no answer from the Coordinator".into())
}

fn status(address: &str) -> Result<StatusReport, String> {
    request(address, &Message::StatusRequest, |answer| match answer {
        Message::Status(report) => Some(report),
        _ => None,
    })
}

fn run(args: &[&str]) -> Result<(), String> {
    match args {
        ["keygen", path] => {
            let key = OsEnv::new("dp-operator").and_then(|mut env| env.random()).map_err(|e| e.to_string())?;
            write_secret(Path::new(path), &(to_hex(&key.0) + "\n")).map_err(|e| format!("{path}: {e}"))?;
            println!("{}", to_hex(SigningKey::from_bytes(&key.0).verifying_key().as_bytes()));
            Ok(())
        }
        ["sign-registry", path, version, workers @ ..] => {
            let key = secret(path)?;
            let mut listed: Vec<(String, [u8; 32])> = Vec::new();
            for worker in workers {
                let (id, key) = worker.split_once('=').ok_or(USAGE)?;
                if listed.iter().any(|(other, _)| other == id) {
                    return Err(format!("Worker {id:?} is there twice"));
                }
                listed.push((id.to_string(), verification_key(key)?));
            }
            let registry =
                Registry { version: version.parse().map_err(|_| "VERSION is not a number")?, workers: listed };
            print(&registry.sign(&key))
        }
        ["revoke", path, worker, key] => {
            print(&Revocation::sign(worker, verification_key(key)?, &secret(path)?).print())
        }
        ["send", address, path] => {
            let message = signed_file(path)?;
            let what = match &message {
                Message::Registry(r) => format!("version {} of the Worker registry", r.registry.version),
                Message::Revocation(r) => format!("revoke {}", r.worker),
                _ => String::new(),
            };
            command(address, &message, &what)
        }
        [operation @ ("drain" | "register" | "remove"), address, path, serial, worker] => {
            let serial = serial.parse().map_err(|_| "SERIAL is not a number")?;
            let named = Operation::parse(operation).ok_or(USAGE)?;
            let signed = SignedCommand::sign(serial, named, worker, &secret(path)?);
            command(address, &Message::Operator(signed), &format!("{operation} {worker}"))
        }
        ["status", address] => print(status(address)?.render().as_bytes()),
        ["status", address, "--canonical"] => print(&status(address)?.print()),
        _ => Err(USAGE.into()),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args.iter().map(String::as_str).collect::<Vec<_>>()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("dp-operator: {message}");
            ExitCode::from(2)
        }
    }
}

# Architecture: the dynamic picture

What happens at run time: who talks to whom, in what order, and how a
prover call becomes a label. The companion document,
[architecture-static.md](architecture-static.md), shows the parts
themselves.

The diagrams are Mermaid; GitHub renders them, and so does VS Code with a
Mermaid preview extension.

## 1. A Session on one machine

`cargo creusot` starts `dp-frontend`, which starts why3find in dispatch
mode. why3find keeps the proof strategy; every prover call comes to the
front end as a message.

```mermaid
sequenceDiagram
    participant C as cargo creusot
    participant FE as dp-frontend
    participant W as why3find (dispatch)
    participant S as Solver
    participant D as Project files

    C->>FE: prove (files)
    FE->>FE: check pins against the Lock_File
    FE->>W: start
    W->>FE: goal (gid, path, task)
    W->>FE: prove (rid, gid, prover, limit)
    FE->>W: print (gid, prover)
    W->>FE: printed (bytes, task count)
    FE->>D: look up the Result_Cache
    alt cache hit that validates
        FE->>W: answer (from the entry)
    else miss
        FE->>S: run on the print, in its own process group
        S->>FE: exit status and output
        FE->>W: read-answer (status, output)
        W->>FE: answer-read (valid / unknown / ...)
        FE->>FE: accept and label (dp-core)
        FE->>D: store the cache entry
        FE->>W: answer (rid, result)
    end
    W->>FE: done
    W->>D: write proof.json
    FE->>D: final write: add the label of every goal
```

## 2. A prover call on the Cluster

The Coordinator only routes. The Worker signs its Result, and the front
end checks the signature and everything the Result claims before it
counts for anything.

```mermaid
sequenceDiagram
    participant FE as dp-frontend
    participant CO as dp-coordinator
    participant WK as dp-worker
    participant S as Solver

    CO->>WK: challenge (random bytes)
    WK->>CO: worker-hello (provers, binaries, Calibrations), signed over the challenge
    CO->>CO: the registry lists this Worker with this key, and it is not revoked
    CO->>WK: welcome (incarnation)
    FE->>CO: frontend-hello
    CO->>FE: welcome (incarnation), registry, revocations
    FE->>CO: blob (the print), once for all Jobs that name it
    FE->>CO: submit (job: prover, hash of the print, reference limit, seed)
    CO->>CO: pick an idle Worker that offers the prover with a pinned binary
    CO->>WK: assign (job, local limit, Calibration)
    WK->>CO: blob-request (hash of the print)
    CO->>WK: blob
    WK->>WK: the blob has the hash that the job names
    WK->>WK: check the solver binary against its pins
    WK->>S: run
    S->>WK: output
    WK->>CO: result (signed fields)
    CO->>FE: result (forwarded)
    FE->>FE: signature valid, Worker registered and not revoked,<br/>job was submitted, limit and imports consistent
    FE->>FE: task hash is that of the local print
    FE->>FE: label
    loop while connected
        WK-->>CO: heartbeat
        FE-->>CO: heartbeat
    end
```

## 3. The life of one prover call in the front end

The front-end machine in `dp-core` holds each open call in one place.

```mermaid
stateDiagram-v2
    [*] --> Printing: prover call
    Printing --> [*]: cache hit that is accepted (answered)
    Printing --> Queued: local, no free solver slot
    Printing --> Local: local, slot free
    Printing --> Remote: Session uses the Cluster (jobs submitted)
    Queued --> Local: a slot becomes free
    Remote --> Queued: Cluster lost, or the Cluster did not run the job
    Local --> [*]: run ended, answered
    Remote --> [*]: race decided, answered
    Local --> Certifying: reported proof that needs a certificate
    Remote --> Certifying: reported proof that needs a certificate
    Printing --> Certifying: cached proof that needs a certificate
    Certifying --> [*]: checker outcome, answered
    Queued --> [*]: cancelled
    Local --> [*]: cancelled
    Remote --> [*]: cancelled
```

## 4. From a solver's answer to a label

There are two routes to a proof label and no others. Everything else is a
non-proof outcome.

```mermaid
flowchart TD
    start(["A run ended with a Result"]) --> remote{"From the Cluster?"}
    remote -->|yes| auth{"Authentic: signature, registered,<br/>not revoked, submitted,<br/>limit and imports consistent?"}
    auth -->|no| discard["Discarded:<br/>never labelled, job stays open"]
    auth -->|yes| bound
    remote -->|no| bound{"Task hash equals the local print's,<br/>and the print is one task?"}
    bound -->|no| discard
    bound -->|yes| valid{"Answer is Valid?"}
    valid -->|no| np["Non-proof outcome<br/>(timeout, unknown, invalid, failed)"]
    valid -->|yes| crit{"Unpatched_Solver with a pinned binary,<br/>no imports, no import mark,<br/>no partition, certify-all off?"}
    crit -->|yes| ps(["proved-standalone"])
    crit -->|no| certon{"Certification on?"}
    certon -->|no| unchecked["unchecked"]
    certon -->|yes| cert["Certification (section 5)"]
    cert --> facts{"Proof produced, in the supported fragment,<br/>checker and signature pinned,<br/>checked against the local print,<br/>accepted, stored, no trusted step,<br/>both deadlines kept?"}
    facts -->|all| certified(["certified"])
    facts -->|"all but the trusted step"| ci["checked-incomplete"]
    facts -->|otherwise| unchecked
```

## 5. Certification

A proof from the proof-producing solver is never believed. It is read,
screened, and checked by the pinned checker against this machine's own
print of the goal.

```mermaid
sequenceDiagram
    participant FE as dp-frontend
    participant W as why3find
    participant P as Proof producer (cvc5), local or on a Worker
    participant K as Ethos (pinned)
    participant ST as .dp-certs

    FE->>W: print (goal, cvc5, certifying pipeline)
    W->>FE: printed (the reference)
    FE->>ST: is a certificate stored for this print?
    alt stored
        ST->>FE: proof (not trusted: checked again)
    else not stored
        FE->>P: prove with a proof
        P->>FE: proof text
    end
    FE->>FE: fragment check: only assume / step commands,<br/>every rule declared by the pinned signature
    FE->>FE: hash the checker binary, compare with the pins
    FE->>K: check the proof against the reference
    K->>FE: correct / not
    FE->>ST: store goal, proof and manifest atomically
    FE->>FE: label from the facts of the check
```

Two deadlines bound this, when they are set
(`certification.proof_deadline_seconds` and
`certification.label_deadline_seconds`). At the proof deadline the Goal
must have its proof; at the certification deadline the certificate must be
checked and stored. A goal that misses either is `unchecked` from then
on: the producer or checker is stopped, and a later certificate changes
nothing. Without the options there is no deadline.

Every certificate that the checker accepts is stored, also one with
trusted steps, which gives `checked-incomplete`. If storing fails, the
goal is `unchecked`.

## 6. A Result_Cache lookup

The cache directory is not trusted to hold what its file names say.

```mermaid
flowchart TD
    q(["Prover call, after its print"]) --> key["Encode the lookup fields:<br/>goal path, task hash, driver, prover, version,<br/>seed, limit, import mark, options"]
    key --> file{"File under the hash<br/>of the encoding?"}
    file -->|no| miss(["Miss: run the solver"])
    file -->|yes| decode{"Decodes, and is canonical?"}
    decode -->|no| miss
    decode -->|yes| same{"Stored lookup fields<br/>equal the wanted ones?"}
    same -->|no| miss
    same -->|yes| val{"Binary pinned in today's Lock_File,<br/>limit is the Calibration scaling,<br/>import-set hash matches?"}
    val -->|no| miss
    val -->|yes| worker{"Entry holds a Worker's Result?"}
    worker -->|yes| again{"Authentic under this<br/>Session's registry?"}
    again -->|no| miss
    again -->|yes| lab
    worker -->|no| lab["Label it as a Result received now<br/>(section 4)"]
    lab --> hit(["Hit: answer why3find"])
```

## 7. A race, and losing the Cluster

With several seeds or a Portfolio, one prover call becomes several Jobs.
The first proof wins.

```mermaid
sequenceDiagram
    participant FE as dp-frontend
    participant CO as dp-coordinator
    participant A as Worker A
    participant B as Worker B

    FE->>CO: submit (job, seed 0)
    FE->>CO: submit (job, seed 1)
    CO->>A: assign (seed 0)
    CO->>B: assign (seed 1)
    B->>CO: result (valid)
    CO->>FE: result
    FE->>FE: accepted and proved: the race is decided
    FE->>CO: cancel (seed 0)
    CO->>A: cancel
    A->>A: kill the solver's process group
    Note over FE: A Result of the ended race that still arrives is labelled<br/>and logged, and changes no verdict
```

```mermaid
flowchart TD
    closed(["The connection closed"]) --> again["Connect again, until the<br/>silence limit has passed"]
    again -->|"another start of the Coordinator<br/>(a new incarnation)"| replace["Submit every open Job again,<br/>as a new Job"]
    again -->|not reached| lost
    lost(["Coordinator silent past the limit"]) --> leave["Leave the Cluster for this Session"]
    leave --> move["Every call that was on the Cluster<br/>is queued for a local solver"]
    move --> run["Local slots take them, oldest first"]
    deadline(["A race, or a goal in all,<br/>passes its deadline"]) --> best["Answer with the most informative<br/>outcome of the jobs that ended"]
```

## 8. The Coordinator and a Worker

```mermaid
stateDiagram-v2
    state "Job in the Coordinator" as J {
        [*] --> Queued: submit
        Queued --> Running: an idle Worker offers the prover
        Running --> [*]: result forwarded to the front end
        Running --> Queued: its Worker was lost (up to the retry limit)
        Running --> [*]: retries used up, front end told it failed
        Queued --> [*]: cancelled, or its front end was lost
        Queued --> Queued: no eligible Worker can run it, front end told
    }
```

```mermaid
stateDiagram-v2
    state "Worker" as W {
        [*] --> Disconnected
        Disconnected --> Idle: connected, challenge answered
        Idle --> Fetching: assign
        Fetching --> Running: the print is there, with the right hash
        Fetching --> Idle: cancel, or the print does not come
        Running --> Idle: solver exited, signed Result sent
        Running --> Idle: cancel, solver killed
        Running --> Idle: solver could not start, failure sent
        Idle --> Disconnected: Coordinator silent or connection closed
        Running --> Disconnected: same, solver killed
    }
```

## 9. An operator command

The operator has two keys. The signing key stays offline: it signs the
Worker registry and the revocations, which are files that can travel over
any channel. The command key signs the commands to a running Coordinator
(drain, register, remove), each with a serial number. The Coordinator
applies all of them, but the front end enforces a registry and a
revocation by itself, because the Coordinator is not trusted.

```mermaid
sequenceDiagram
    participant OP as Operator
    participant CO as dp-coordinator
    participant WK as Worker w
    participant FE as dp-frontend

    OP->>OP: dp-operator revoke: sign (w, its key) offline
    OP->>CO: dp-operator send: revocation
    CO->>CO: signature valid, and the registry lists w with this key?
    CO->>OP: operator-result (taken / refused)
    CO->>WK: connection dropped, its Job requeued
    CO->>FE: revocation (as the operator signed it)
    FE->>FE: verify the operator's signature itself
    FE->>FE: store the revocation, refuse Results of w from now on
    Note over CO,WK: drain: w gets no new Job, its current one ends normally
```

## 10. Offline replay

`dp-replay` confirms the labels in `proof.json` without the network and
without trusting the cache.

```mermaid
flowchart TD
    s(["dp-replay on a project"]) --> lock{"Lock_File hash recorded in proof.json<br/>equals today's Lock_File?"}
    lock -->|no| mm["lock-mismatch: nothing confirmed"]
    lock -->|yes| each["For each goal with a proof label"]
    each --> dec{"dp entry decodes and is canonical?"}
    dec -->|no| nc(["not confirmed"])
    dec -->|yes| print["Print the goal again with why3find"]
    print --> th{"Task hash equals the recorded one?"}
    th -->|no| nc
    th -->|yes| kind{"Label"}
    kind -->|proved-standalone| run["Run the pinned solver on the print,<br/>recorded seed and scaled limit"]
    run --> ok{"Valid?"}
    ok -->|yes| conf(["confirmed"])
    ok -->|"invalid"| contra(["contradicted"])
    ok -->|otherwise| nc
    kind -->|certified| load["Load the certificate entry,<br/>check it against its manifest"]
    load --> chk{"Stored goal equals the new print,<br/>fragment check passes,<br/>pinned checker accepts?"}
    chk -->|yes| conf
    chk -->|no| nc
```

## 11. Traces and their validation

```mermaid
sequenceDiagram
    participant M as Machine (dp-core)
    participant SH as Shell
    participant T as Trace
    participant V as trace_check.py + TLC

    SH->>M: step (state, input)
    M->>SH: new state, effects, TLA+ action name
    SH->>T: record (component, number, action, time, input, effects)
    SH->>SH: carry out the effects
    Note over T: in memory by default (last records),<br/>written to .dp-cache/last-trace if the Session fails
    V->>T: read a complete trace
    V->>V: every recorded step is a step of Cluster.tla
```

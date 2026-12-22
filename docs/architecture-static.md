# Architecture: the static picture

What the project is made of and how the parts depend on each other. The
companion document, [architecture-dynamic.md](architecture-dynamic.md),
shows what the parts do at run time.

The project is a proving backend for [Creusot](https://github.com/creusot-rs/creusot).
Creusot turns Rust into verification conditions, and why3find proves them
by calling SMT solvers. This backend takes over the solver calls: it runs
them on the local machine or on a cluster, caches results, and decides
which results count as proofs.

The diagrams are Mermaid; GitHub renders them, and so does VS Code with a
Mermaid preview extension.

## 1. The programs and what surrounds them

Five programs are built from this repository, those whose names start with
`dp-`. Everything else in the picture is an external tool that the
Lock_File pins.

```mermaid
flowchart LR
    subgraph user["Developer's machine"]
        creusot["cargo creusot<br/>(patched: --backend)"]
        fe["dp-frontend"]
        w3f["why3find<br/>(patched: dispatch mode)"]
        replay["dp-replay"]
        solversL["Solvers<br/>Alt-Ergo, Z3, cvc5, CVC4"]
        ethos["Ethos checker<br/>+ CPC signature"]
        files[("Project files<br/>proof.json, .dp-cache/,<br/>.dp-certs/, dp.toml")]
    end
    subgraph cluster["Cluster (optional)"]
        coord["dp-coordinator"]
        oper["dp-operator<br/>(the operator's tool)"]
        worker["dp-worker (many)"]
        solversW["Solvers"]
    end
    lock[("deps/lock.toml<br/>pinned hashes")]

    creusot --> fe
    fe <-->|"dispatch messages<br/>over a pipe"| w3f
    fe --> solversL
    fe --> ethos
    fe <--> files
    fe <-->|"dp protocol, TCP"| coord
    coord <-->|"dp protocol, TCP"| worker
    oper -->|"signed registry,<br/>revocations, commands"| coord
    worker --> solversW
    replay --> files
    replay --> w3f
    replay --> solversL
    replay --> ethos
    lock -.-> fe
    lock -.-> worker
    lock -.-> replay
```

## 2. The crates and their dependencies

An arrow points from a crate to a crate it depends on. `dp-core` and
`dp-formats` depend on nothing in the workspace.

```mermaid
flowchart TD
    subgraph programs["Programs"]
        frontend["dp-frontend"]
        coordinator["dp-coordinator"]
        workerc["dp-worker"]
        replayc["dp-replay"]
        pool["dp-pool<br/>Lemma_Pool"]
    end
    subgraph libs["Libraries"]
        shell["dp-shell<br/>Env, solver runner,<br/>file store, trace"]
        cert["dp-cert<br/>proof production,<br/>checker, certificate store"]
        canon["dp-canon<br/>(empty, stage 6)"]
    end
    subgraph base["Base"]
        core["dp-core<br/>pure decisions,<br/>verified with Creusot"]
        formats["dp-formats<br/>strict codecs"]
    end

    frontend --> cert
    frontend --> shell
    frontend --> core
    frontend --> formats
    coordinator --> shell
    coordinator --> core
    coordinator --> formats
    workerc --> cert
    workerc --> shell
    workerc --> core
    workerc --> formats
    replayc --> cert
    replayc --> shell
    replayc --> core
    replayc --> formats
    pool --> shell
    pool --> core
    pool --> formats
    shell --> core
    shell --> formats
    cert --> core
    cert --> formats
    canon --> formats
```

`dp-replay` uses `dp-shell` without its `cluster` feature, so the replay
tool contains no networking code.

## 3. The layering rule: pure core, thin shells

Every decision that affects a label is a pure function in `dp-core`. The
shells compute facts, call the core, and carry out the effects it
returns. The shells reach the outside world only through the `Env` trait,
which has a production implementation and a simulated one.

```mermaid
flowchart TD
    subgraph coreL["dp-core: no I/O, no clock, no randomness"]
        machines["State machines<br/>frontend, coord, worker"]
        decisions["Decision functions<br/>verdict, labels, cache_key,<br/>calibration, config, fragment"]
    end
    subgraph shellL["Shells: one per program"]
        session["dp-frontend session"]
        cshell["dp-coordinator shell"]
        wshell["dp-worker shell"]
    end
    subgraph envL["Env trait (dp-shell)"]
        env["clock, network, solver processes, file store"]
    end
    os["OsEnv<br/>TCP, OS clock,<br/>process groups, file system"]
    sim["SimEnv (dp-testkit)<br/>virtual clock, faulty network,<br/>scripted solvers, simulated files"]

    session -->|"Input"| machines
    machines -->|"Effects"| session
    cshell --> machines
    wshell --> machines
    machines --> decisions
    session --> env
    cshell --> env
    wshell --> env
    env --- os
    env --- sim
```

`tools/purity-check` enforces the top box: it scans `dp-core` for banned
interfaces and checks its dependency closure against an allow-list.

## 4. The modules of dp-core

```mermaid
flowchart LR
    subgraph machinesM["Machines (Input -> State, Effects)"]
        frontendM["frontend.rs<br/>one Session"]
        coordM["coord.rs<br/>job queue, Workers"]
        workerM["worker.rs<br/>one Job at a time"]
    end
    subgraph decide["Decisions"]
        verdict["verdict.rs<br/>accept_result, accept_remote,<br/>label, record_verdict,<br/>label_from_checker_output"]
        labels["labels.rs<br/>classify, most_informative"]
        cachek["cache_key.rs<br/>encode_key, lookup_ok,<br/>validate_entry"]
        calib["calibration.rs<br/>scale"]
        config["config.rs<br/>validate_config"]
        fragment["fragment.rs<br/>fragment_ok"]
    end
    frontendM --> verdict
    frontendM --> labels
    coordM --> calib
    verdict --> labels
    cachek --> calib
```

## 5. Labels

A goal ends a Session with one label. Only two labels are proofs, and
each has exactly one route (see the dynamic document, section 4).

```mermaid
flowchart TD
    label["Label"]
    label --> ps["proved-standalone<br/>(proof)"]
    label --> cert["certified<br/>(proof)"]
    label --> np["non-proof outcome"]
    np --> o1["standalone-invalid"]
    np --> o2["checked-incomplete"]
    np --> o3["unchecked"]
    np --> o4["dependent-invalid"]
    np --> o5["timeout"]
    np --> o6["unknown"]
    np --> o7["failed"]
    np --> o8["unresolved"]
```

The non-proof outcomes are listed in their information order, most
informative first. When a goal has several runs and no proof, it gets the
most informative outcome among them.

## 6. Data formats and where they live

Every exchanged format has a grammar in `docs/formats/`, a strict codec,
a round-trip test and a fuzz target, listed in `docs/formats/index.toml`.

```mermaid
flowchart LR
    subgraph wire["On the wire"]
        dispatch["dispatch<br/>frontend <-> why3find"]
        proto["protocol messages<br/>frontend, coordinator, worker"]
        result["Result message<br/>signed by the Worker"]
        registry["Worker registry and revocations<br/>signed by the operator"]
        status["status report<br/>coordinator -> operator"]
    end
    subgraph disk["On disk, in the project"]
        proofjson["proof.json<br/>+ dp extension per goal"]
        cache[".dp-cache/<br/>Result_Cache entries"]
        certs[".dp-certs/<br/>certificate entries"]
        trace["event trace"]
        dptoml["dp.toml<br/>configuration"]
    end
    subgraph repo["In the repository"]
        lockf["deps/lock.toml<br/>Lock_File"]
    end
    sexp["canonical S-expression<br/>(one printed form per value)"]

    dispatch --> sexp
    proto --> sexp
    result --> sexp
    registry --> sexp
    status --> sexp
    proofjson --> sexp
    cache --> sexp
    certs --> sexp
    trace --> sexp
    dptoml --> toml["TOML"]
    lockf --> toml
```

For the Result message, the cache entry, the Lock_File and the
`proof.json` extension, a decoder accepts an input only if it is byte for
byte the canonical print of what it reads as.

## 7. Trust: what a proof label rests on

```mermaid
flowchart TD
    subgraph trusted["Trusted for a proof label"]
        core2["dp-core decision functions<br/>(proved with Creusot)"]
        pinsolver["Pinned Unpatched_Solver binaries<br/>(for proved-standalone)"]
        checker["Pinned Ethos + CPC signature<br/>(for certified)"]
        w3["why3find printing the goal"]
        lockt["Lock_File and the local file system"]
    end
    subgraph untrusted["Not trusted"]
        coordU["Coordinator"]
        net["Network"]
        workersU["Workers beyond their signature"]
        cacheU["Result_Cache contents"]
        storeU["Certificate_Store contents"]
        producer["Proof-producing solver"]
    end
    untrusted -->|"everything from here is<br/>checked again locally"| trusted
```

`docs/tcb.toml` lists every trusted item and assumption, and
`tools/tcb-check` keeps it in step with the requirements and the
Lock_File.

## 8. How each part is verified

```mermaid
flowchart LR
    subgraph code["Code"]
        coreV["dp-core"]
        shellsV["Shells"]
        formatsV["dp-formats, dp-cert"]
        protoV["Cluster protocol"]
        labelV["Label rule"]
    end
    creusotT["Creusot proofs<br/>(310 files)"] --> coreV
    kani["Kani harnesses"] --> coreV
    prop["Property tests"] --> coreV
    prop --> formatsV
    mut["Mutation gate"] --> coreV
    mut --> formatsV
    simT["Simulation (tests/sim)<br/>faults, adversary"] --> shellsV
    integ["Integration tests<br/>real tools"] --> shellsV
    fuzz["Fuzz targets"] --> formatsV
    tlc["TLA+ model, TLC<br/>+ trace validation"] --> protoV
    lean["Lean proof<br/>verdict_sound"] --> labelV
    canary["Canaries<br/>false goals must not be proved"] --> shellsV
```

Process checks keep the above honest: `tools/traceability-check`
(every requirement maps to artifacts and CI jobs that exist),
`tools/tcb-check`, `tools/purity-check`, `tools/patch-check` and
`tools/lock-check`.

## 9. Repository layout

```mermaid
flowchart TD
    root["repository"]
    root --> crates["crates/<br/>the ten workspace crates"]
    root --> tests["tests/<br/>sim, integration, diff,<br/>replay, certs, canaries"]
    root --> fuzzd["fuzz/<br/>one directory per target"]
    root --> tools["tools/<br/>the five checkers and the mutation gate"]
    root --> verification["verification/<br/>tla/, kani/"]
    root --> proofs["proofs/lean/"]
    root --> docsd["docs/<br/>formats/, tcb, traceability"]
    root --> ci["ci/jobs/<br/>one script per CI job"]
    root --> deps["deps/ and patches/<br/>Lock_File, dependency patches"]
    root --> evald["eval/<br/>corpus, scripts, raw results"]
    root --> kiro[".kiro/specs/<br/>requirements, design, tasks"]
```

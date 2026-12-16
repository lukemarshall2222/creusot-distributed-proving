------------------------------ MODULE Coordinator ------------------------------
(* The protocol of a Session (R1.1, R1.2, R1.4 to R1.7): the Front_End, the
   Coordinator, the Workers, the network between them, the operator, and the
   faults of R1.6. It models what the requirements ask for. Cluster.tla models
   the Coordinator machine as it is built, and Acceptance.tla which Results
   are accepted from a Coordinator that does not follow any specification.

   Every variant of TlaAction (crates/dp-core/src/trace.rs) is an action here
   with the same name; crates/dp-core/tests/actions.rs checks that. Where two
   components have a step of one name, the action is the disjunction of both.

   Network. `net` is a bag of messages: a copy of a message is an element with
   another `copy`. Messages arrive in any order, and some are lost or come
   twice. A message is its own identifier: two messages with equal fields but
   `copy` are the same message (R1.6 criteria 11 to 13). When the Coordinator
   stops, its connections end: what was under way to it, or from it to the
   Front_End, is gone, and what is sent to it meanwhile is lost.

   Time. Only the Front_End's clock is a variable: `age` counts the ticks
   since a Goal was escalated. The silence limits are steps that may happen at
   any time, so every order of timeouts and messages is covered; a timeout of
   a peer that is there (a message came late) counts as a fault.

   Faults. `faults` bounds them, so a fault schedule is finite (P1.6.1).

   Not modelled: the members of a Race beyond the first (a Race has one Job,
   and one more for each new incarnation; task 19.4), certification (21.4),
   Lemma traffic (27.1), a registry that does not list a connected Worker any
   more (for the Coordinator the loss of that Worker, as a timeout is), and
   steps that change no state: a status report, and a command that is not the
   operator's or that names an unknown Worker.

   A Goal here stands for a pair of a Session and a Goal_Version. *)
EXTENDS Integers, FiniteSets

CONSTANTS
  \* @type: Set(GOAL);
  Goals,
  \* @type: Set(WORKER);
  Workers,
  \* @type: GOAL;
  NoGoal,
  \* @type: WORKER;
  NoWorker,
  \* The Workers that are registered at the start.
  \* @type: Set(WORKER);
  Registered,
  \* What a Worker can offer for the Goals' prover: its Calibration, or
  \* Unlisted or Uncalibrated.
  \* @type: Set(Int);
  Offers,
  \* The cluster option is set.
  \* @type: Bool;
  ClusterOn,
  \* The fallback option: "local" or "unresolved".
  \* @type: Str;
  Fallback,
  \* A Job is assigned at most 1 + Retries times (TBD-6).
  \* @type: Int;
  Retries,
  \* The per-goal deadline, in ticks (TBD-3).
  \* @type: Int;
  Deadline,
  \* How many incarnations of the Coordinator there can be.
  \* @type: Int;
  MaxIncarnation,
  \* How many Jobs a Race can have: the first, and one more for each time that
  \* the Session joins again.
  \* @type: Int;
  MaxJobs,
  \* @type: Int;
  MaxFaults,
  \* How many commands the operator gives.
  \* @type: Int;
  MaxCommands,
  \* The Front_End may also receive what no Coordinator sent.
  \* @type: Bool;
  Hostile

ASSUME Fallback \in {"local", "unresolved"}
ASSUME Deadline > 0 /\ MaxIncarnation > 0 /\ MaxJobs > 0 /\ Retries >= 0
ASSUME Registered \subseteq Workers

(* Offers that are no Calibration: the prover is not offered, its solver
   binary has no hash in the Lock_File (R1.1 criterion 4), or it has no
   positive finite Calibration (R1.4 criterion 3). Their numbers are above
   every Calibration of the configurations (which TLC reads no negative
   numbers from). *)
NotOffered   == 0
Unlisted     == 100
Uncalibrated == 101

(* The reference time limit of every Job, and its scaling (R1.4). *)
Reference   == 2
Scale(v, r) == v * r

(* A Job identifier: its Goal and its number in the Goal's Race. *)
JobIds == Goals \X (1..MaxJobs)
NoJob  == <<NoGoal, 0>>

(* What a Worker runs: a Job and the number of the attempt. *)
NoRun == [j |-> NoJob, a |-> 0]

(* @typeAlias: job = <<GOAL, Int>>;
   @typeAlias: msg = { k: Str, j: $job, w: WORKER, a: Int, l: Int, x: Str, copy: Int };
   @typeAlias: verdict = { label: Str, src: Str, w: WORKER, c: Int };
   @typeAlias: held = { st: Str, w: WORKER, tries: Int, told: Bool };
   @typeAlias: run = { j: $job, a: Int };
   @typeAlias: race = { n: Int, st: Str }; *)
Coordinator_aliases == TRUE

VARIABLES
  \* ---- The Front_End
  \* "idle", "running" or "finished" (proof.json is written).
  \* @type: Str;
  phase,
  \* "unknown", "announced", "fast" (in the Local_Fast_Pass), "local" (ended
  \* by the cache or the Local_Fast_Pass) or "escalated".
  \* @type: GOAL -> Str;
  stage,
  \* The Verdicts that were recorded: a set, so that two would show.
  \* @type: GOAL -> Set($verdict);
  verdict,
  \* A local solver process runs for the Goal.
  \* @type: GOAL -> Bool;
  solving,
  \* Ticks since the escalation.
  \* @type: GOAL -> Int;
  age,
  \* The newest Job of the Goal's Race: "none", "new" (not submitted), "open"
  \* or "ended".
  \* @type: GOAL -> $race;
  race,
  \* The number of the join that the Front_End last heard of; 0 before the
  \* first. dp-core compares its connection and the Coordinator's incarnation:
  \* every join has another number, and a new incarnation is joined anew.
  \* @type: Int;
  heardJoin,
  \* @type: Bool;
  fellBack,
  \* The revoked credentials that the Front_End knows of.
  \* @type: Set(<<WORKER, Int>>);
  knownRevoked,
  \* ---- The Coordinator
  \* @type: Bool;
  up,
  \* @type: Int;
  inc,
  \* The Front_End is connected to it.
  \* @type: Bool;
  session,
  \* How often the Session joined, over all incarnations.
  \* @type: Int;
  joins,
  \* @type: Set(WORKER);
  registered,
  \* The number of the Worker's newest credential.
  \* @type: WORKER -> Int;
  credential,
  \* @type: Set(<<WORKER, Int>>);
  revoked,
  \* @type: Set(WORKER);
  drained,
  \* @type: Set(WORKER);
  connected,
  \* The Workers with a heartbeat timeout since their last connection.
  \* @type: Set(WORKER);
  timedOut,
  \* The eligible set, as the Coordinator keeps it.
  \* @type: Set(WORKER);
  eligible,
  \* @type: WORKER -> Int;
  offer,
  \* "none", "queued", "running" or "ended"; the Worker that runs it; how
  \* often it was assigned; whether the Front_End was told that no Worker is
  \* eligible.
  \* @type: $job -> $held;
  held,
  \* ---- The Workers
  \* The Worker has a connection on which it was accepted.
  \* @type: WORKER -> Bool;
  online,
  \* @type: WORKER -> $run;
  runs,
  \* The assignments that the Worker has processed: Job and attempt.
  \* @type: WORKER -> Set($run);
  seen,
  \* ---- The network and the environment
  \* @type: Set($msg);
  net,
  \* @type: Int;
  faults,
  \* @type: Int;
  commands,
  \* ---- History, read by the properties alone
  \* The Goals with a Cluster submission.
  \* @type: Set(GOAL);
  submitted,
  \* Where the first proof label outside a Race came from, or "none".
  \* @type: GOAL -> Str;
  localProof,
  \* How often each Job was assigned, over all incarnations.
  \* @type: $job -> Int;
  assigned

frontEnd    == <<phase, stage, verdict, solving, age, race, heardJoin, fellBack, knownRevoked, submitted, localProof>>
operator    == <<registered, credential, revoked, drained>>
peers       == <<up, inc, session, joins, connected, timedOut, eligible, offer>>
jobs        == <<held, assigned>>
workers     == <<online, runs, seen>>
\* @type: () => <<Int, Int>>;
environment == <<faults, commands>>

vars == <<frontEnd, operator, peers, jobs, workers, net, environment>>

--------------------------------------------------------------------------------
(* Messages. `j` is the Job, or the Goal with the number 0; `a` an attempt, an
   incarnation or a credential; `l` a local time limit, or the credential that
   a Result is signed with; `x` an answer. *)
\* @type: (Str, $job, WORKER, Int, Int, Str) => $msg;
Msg(k, j, w, a, l, x) == [k |-> k, j |-> j, w |-> w, a |-> a, l |-> l, x |-> x, copy |-> 1]

ToCoordinator == {"submit", "cancel", "result", "cancelled", "notrun"}
ToFrontEnd    == {"beat", "fresult", "ffailed", "fnoworker", "fcancelled", "frevoked"}
ToWorker      == {"assign", "cancelat"}

SubmitMsg(j)            == Msg("submit", j, NoWorker, 0, 0, "")
CancelMsg(g)            == Msg("cancel", <<g, 0>>, NoWorker, 0, 0, "")
AssignMsg(j, w, try, l) == Msg("assign", j, w, try, l, "")
CancelAtMsg(j, w, try)  == Msg("cancelat", j, w, try, 0, "")
BeatMsg(i)              == Msg("beat", NoJob, NoWorker, i, 0, "")
FailedMsg(j)            == Msg("ffailed", j, NoWorker, 0, 0, "")
NoWorkerMsg(j)          == Msg("fnoworker", j, NoWorker, 0, 0, "")
RevokedMsg(w, c)        == Msg("frevoked", NoJob, w, c, 0, "")

(* What is sent to a Coordinator that is down is lost. *)
\* @type: Set($msg) => Set($msg);
Sent(ms) == {m \in ms : up \/ m.k \notin ToCoordinator}

--------------------------------------------------------------------------------
(* The Front_End. *)

\* @type: (Str, Str, WORKER, Int) => $verdict;
Verdict(label, src, w, c) == [label |-> label, src |-> src, w |-> w, c |-> c]

Open(g) == stage[g] = "escalated" /\ verdict[g] = {}

(* The cancellations that go out when these Goals get their Verdicts (R1.5
   criterion 3). *)
\* @type: Set(GOAL) => Set($msg);
Cancellations(gs) == {CancelMsg(g) : g \in gs \cap submitted}

(* The Race of a Goal that has its Verdict is over. *)
\* @type: $race => $race;
Over(r) == [r EXCEPT !.st = IF r.st = "none" THEN "none" ELSE "ended"]

FrontEndSessionStart ==
  /\ phase = "idle"
  /\ phase' = "running"
  /\ UNCHANGED <<stage, verdict, solving, age, race, heardJoin, fellBack, knownRevoked, submitted, localProof>>
  /\ UNCHANGED <<operator, peers, jobs, workers, net, environment>>
SessionStart == FrontEndSessionStart

(* The Front_End starts proving a Goal. *)
GoalAnnounced(g) ==
  /\ phase = "running" /\ stage[g] = "unknown"
  /\ stage' = [stage EXCEPT ![g] = "announced"]
  /\ UNCHANGED <<phase, verdict, solving, age, race, heardJoin, fellBack, knownRevoked, submitted, localProof>>
  /\ UNCHANGED <<operator, peers, jobs, workers, net, environment>>

(* The Result_Cache has an entry that gets a proof label (R1.2 criterion 4,
   R1.5 criterion 13). *)
CacheHit(g) ==
  /\ phase = "running" /\ stage[g] = "announced"
  /\ stage' = [stage EXCEPT ![g] = "local"]
  /\ verdict' = [verdict EXCEPT ![g] = @ \cup {Verdict("proved", "cache", NoWorker, 0)}]
  /\ localProof' = [localProof EXCEPT ![g] = "cache"]
  /\ UNCHANGED <<phase, solving, age, race, heardJoin, fellBack, knownRevoked, submitted>>
  /\ UNCHANGED <<operator, peers, jobs, workers, net, environment>>

(* No such entry: the Local_Fast_Pass starts (R1.2 criterion 1). *)
ProverCall(g) ==
  /\ phase = "running" /\ stage[g] = "announced"
  /\ stage' = [stage EXCEPT ![g] = "fast"]
  /\ solving' = [solving EXCEPT ![g] = TRUE]
  /\ UNCHANGED <<phase, verdict, age, race, heardJoin, fellBack, knownRevoked, submitted, localProof>>
  /\ UNCHANGED <<operator, peers, jobs, workers, net, environment>>

(* The Local_Fast_Pass ends with a proof: the Goal stays local (R1.2
   criterion 2). *)
FastPassProof(g) ==
  /\ solving[g] /\ stage[g] = "fast"
  /\ solving' = [solving EXCEPT ![g] = FALSE]
  /\ stage' = [stage EXCEPT ![g] = "local"]
  /\ verdict' = [verdict EXCEPT ![g] = @ \cup {Verdict("proved", "fast", NoWorker, 0)}]
  /\ localProof' = [localProof EXCEPT ![g] = "fast"]
  /\ UNCHANGED <<phase, age, race, heardJoin, fellBack, knownRevoked, submitted>>
  /\ UNCHANGED <<operator, peers, jobs, workers, net, environment>>

(* It ends without one: the Goal is escalated (R1.2 criterion 3). Its Race has
   one Job. After the switch to the fallback, and without the cluster option
   (R1.1 criterion 8), the Race ends as it is formed (R2.2 criterion 20), and
   the fallback option decides (R1.6 criteria 5 and 6). *)
Escalate(g) ==
  /\ solving[g] /\ stage[g] = "fast"
  /\ stage' = [stage EXCEPT ![g] = "escalated"]
  /\ IF ~fellBack /\ ClusterOn
       THEN /\ race' = [race EXCEPT ![g] = [n |-> 1, st |-> "new"]]
            /\ solving' = [solving EXCEPT ![g] = FALSE]
            /\ UNCHANGED verdict
       ELSE IF ClusterOn /\ Fallback = "unresolved"
         THEN /\ verdict' = [verdict EXCEPT ![g] = @ \cup {Verdict("nonproof", "fallback", NoWorker, 0)}]
              /\ solving' = [solving EXCEPT ![g] = FALSE]
              /\ UNCHANGED race
         \* The next local run starts in the same step.
         ELSE UNCHANGED <<verdict, solving, race>>
  /\ UNCHANGED <<phase, age, heardJoin, fellBack, knownRevoked, submitted, localProof>>
  /\ UNCHANGED <<operator, peers, jobs, workers, net, environment>>

(* A local run of the fallback ends (R1.6 criterion 20, R1.5 criterion 13). *)
FallbackExit(g, x) ==
  /\ solving[g] /\ stage[g] = "escalated" /\ verdict[g] = {}
  /\ solving' = [solving EXCEPT ![g] = FALSE]
  /\ verdict' = [verdict EXCEPT ![g] = @ \cup {Verdict(IF x = "proof" THEN "proved" ELSE "nonproof", "fallback", NoWorker, 0)}]
  /\ localProof' = [localProof EXCEPT ![g] = IF x = "proof" THEN "fallback" ELSE @]
  /\ net' = net \cup Sent(Cancellations({g}))
  /\ UNCHANGED <<phase, stage, age, race, heardJoin, fellBack, knownRevoked, submitted>>
  /\ UNCHANGED <<operator, peers, jobs, workers, environment>>

(* A local run of a Goal that has its Verdict is ended, or ends by itself, and
   changes nothing (R1.5 criteria 8 and 17). *)
LateExit(g) ==
  /\ solving[g] /\ verdict[g] # {}
  /\ solving' = [solving EXCEPT ![g] = FALSE]
  /\ UNCHANGED <<phase, stage, verdict, age, race, heardJoin, fellBack, knownRevoked, submitted, localProof>>
  /\ UNCHANGED <<operator, peers, jobs, workers, net, environment>>

FrontEndLocalExit(g) ==
  \/ FastPassProof(g) \/ Escalate(g) \/ LateExit(g)
  \/ \E x \in {"proof", "noproof"} : FallbackExit(g, x)

(* The Front_End submits the open place of a Race (R1.1 criterion 1). It does
   not wait for the Coordinator's welcome: on one connection the Coordinator
   reads the submission after the hello. *)
PrintFacts(g) ==
  /\ phase = "running" /\ ClusterOn /\ ~fellBack
  /\ Open(g) /\ race[g].st = "new"
  /\ race' = [race EXCEPT ![g].st = "open"]
  /\ submitted' = submitted \cup {g}
  /\ net' = net \cup Sent({SubmitMsg(<<g, race[g].n>>)})
  /\ UNCHANGED <<phase, stage, verdict, solving, age, heardJoin, fellBack, knownRevoked, localProof>>
  /\ UNCHANGED <<operator, peers, jobs, workers, environment>>

(* The steps below receive the message m; `rest` is what stays in the net. *)
IsOpenJob(j) ==
  /\ j \in JobIds
  /\ Open(j[1]) /\ race[j[1]].st = "open" /\ race[j[1]].n = j[2]

(* A Result from the Cluster. A Result with a revoked credential proves nothing
   (R1.7 criterion 6), and its Job has failed: it is over at the Coordinator, so
   nobody would run it again (R2.2 criterion 24). One for a Job that is not open
   is late or a copy and changes nothing (R1.6 criterion 13, R2.2 criterion 18).
   With one Job, a Result without a proof ends the Race as well (R2.2 criteria
   11 and 14). *)
\* @type: ($msg, Set($msg)) => Bool;
RemoteResult(m, rest) ==
  /\ m.k = "fresult"
  /\ IF IsOpenJob(m.j)
       THEN LET g == m.j[1] IN
            /\ verdict' = [verdict EXCEPT ![g] = @ \cup
                 {IF <<m.w, m.l>> \in knownRevoked
                    THEN Verdict("nonproof", "report", NoWorker, 0)
                    ELSE Verdict(IF m.x = "proof" THEN "proved" ELSE "nonproof", "cluster", m.w, m.l)}]
            /\ race' = [race EXCEPT ![g] = Over(@)]
            /\ net' = rest \cup Sent(Cancellations({g}))
       ELSE net' = rest /\ UNCHANGED <<verdict, race>>
  /\ UNCHANGED <<phase, stage, solving, age, heardJoin, fellBack, knownRevoked, submitted, localProof>>

(* A Job ended without a Result: a failure report, a no-eligible-Worker
   report or a cancelled report (R1.5 criterion 16, R1.6 criteria 3 and 8). No
   Job of the Race is left, and none gave an outcome: the fallback option
   decides, as after the switch (R1.6 criteria 5 and 6). A Job that no Worker
   can run is still queued at the Coordinator, so it is cancelled. *)
\* @type: ($msg, Set($msg)) => Bool;
FrontEndJobNotRun(m, rest) ==
  /\ m.k \in {"ffailed", "fnoworker", "fcancelled"}
  /\ IF IsOpenJob(m.j)
       THEN LET g == m.j[1] IN
            /\ race' = [race EXCEPT ![g] = Over(@)]
            /\ IF Fallback = "local"
                 THEN solving' = [solving EXCEPT ![g] = TRUE] /\ UNCHANGED verdict
                 ELSE /\ verdict' = [verdict EXCEPT ![g] = @ \cup {Verdict("nonproof", "report", NoWorker, 0)}]
                      /\ UNCHANGED solving
            /\ net' = rest \cup Sent(IF m.k = "fnoworker" \/ Fallback = "unresolved"
                                      THEN Cancellations({g}) ELSE {})
       ELSE net' = rest /\ UNCHANGED <<verdict, race, solving>>
  /\ UNCHANGED <<phase, stage, age, heardJoin, fellBack, knownRevoked, submitted, localProof>>

(* why3find withdraws the prover call that the Goal stands for, because
   another call has proved it: no more is asked of the Cluster. For the Goal this
   is a deadline that comes early, and the same state follows. *)
Withdraw(g) ==
  /\ phase = "running" /\ Open(g)
  /\ verdict' = [verdict EXCEPT ![g] = @ \cup {Verdict("nonproof", "deadline", NoWorker, 0)}]
  /\ age' = [age EXCEPT ![g] = Deadline]
  /\ race' = [race EXCEPT ![g] = Over(@)]
  /\ net' = net \cup Sent(Cancellations({g}))
  /\ UNCHANGED <<phase, stage, solving, heardJoin, fellBack, knownRevoked, submitted, localProof>>
  /\ UNCHANGED <<operator, peers, jobs, workers, environment>>

(* A sign of life of the Coordinator with its incarnation, which the
   implementation says when it welcomes the Session on a connection. A new one
   ends every open Job and puts a replacement Job in its place (R1.6
   criterion 9): the Coordinator dropped the Jobs of the connection before. The
   first join ends none. A welcome of an older connection is not read. *)
\* @type: Int => Bool;
JoinedAnew(i) == i # heardJoin /\ ~(heardJoin = 0 /\ i = 1)
\* @type: ($msg, Set($msg)) => Bool;
ClusterJoined(m, rest) ==
  /\ m.k = "beat"
  /\ net' = rest
  /\ IF fellBack \/ (m.a < heardJoin /\ ~Hostile) THEN UNCHANGED <<heardJoin, race>>
     ELSE /\ heardJoin' = m.a
          /\ race' = IF ~JoinedAnew(m.a) THEN race
                     ELSE [g \in Goals |-> IF Open(g) /\ race[g].st = "open" /\ race[g].n < MaxJobs
                             THEN [n |-> race[g].n + 1, st |-> "new"] ELSE race[g]]
  /\ UNCHANGED <<phase, stage, verdict, solving, age, fellBack, knownRevoked, submitted, localProof>>

(* A revocation with the operator's signature (R1.7 criterion 6). *)
\* @type: ($msg, Set($msg)) => Bool;
FrontEndOperator(m, rest) ==
  /\ m.k = "frevoked"
  /\ net' = rest
  /\ knownRevoked' = knownRevoked \cup {<<m.w, m.a>>}
  /\ UNCHANGED <<phase, stage, verdict, solving, age, race, heardJoin, fellBack, submitted, localProof>>

\* @type: ($msg, Set($msg)) => Bool;
FrontEndReceives(m, rest) ==
  /\ phase = "running"
  /\ \/ RemoteResult(m, rest) \/ FrontEndJobNotRun(m, rest)
     \/ ClusterJoined(m, rest) \/ FrontEndOperator(m, rest)
  /\ UNCHANGED <<operator, peers, jobs, workers, environment>>

(* What a hostile Coordinator or network can make the Front_End receive at any
   time: every message but a Result or a revocation with a signature that it
   cannot make. A Result that a Worker signed is taken as available. *)
\* @type: Set($msg);
Hostilities ==
  {BeatMsg(i) : i \in 1..MaxJobs}
    \cup {Msg(k, j, NoWorker, 0, 0, "") : k \in {"ffailed", "fnoworker", "fcancelled"}, j \in JobIds}
    \cup {Msg("fresult", j, w, 1, 1, x) : j \in JobIds, w \in Registered, x \in {"proof", "noproof"}}

Inject == Hostile /\ \E m \in Hostilities : FrontEndReceives(m, net)

(* The Front_End switches to the fallback (R1.6 criterion 4, R1.1 criterion
   5): the Coordinator is silent, or the connection was not made in time.
   Every Race ends. Switching away from a Coordinator that is up is a fault. *)
ClusterLost ==
  /\ phase = "running" /\ ClusterOn /\ ~fellBack
  /\ IF up THEN faults < MaxFaults /\ faults' = faults + 1 ELSE UNCHANGED faults
  /\ fellBack' = TRUE
  /\ LET gs == {g \in Goals : Open(g)} IN
       /\ race' = [g \in Goals |-> IF g \in gs THEN Over(race[g]) ELSE race[g]]
       /\ IF Fallback = "local"
            THEN /\ solving' = [g \in Goals |-> solving[g] \/ g \in gs]
                 /\ UNCHANGED <<verdict, net>>
            ELSE /\ verdict' = [g \in Goals |-> IF g \in gs
                      THEN verdict[g] \cup {Verdict("nonproof", "fallback", NoWorker, 0)} ELSE verdict[g]]
                 /\ net' = net \cup Sent(Cancellations(gs))
                 /\ UNCHANGED solving
  /\ UNCHANGED <<phase, stage, age, heardJoin, knownRevoked, submitted, localProof, commands>>
  /\ UNCHANGED <<operator, peers, jobs, workers>>

(* The Front_End's clock. A Goal that reaches its deadline gets its Verdict in
   this step (R1.5 criterion 9), whatever the Cluster does. Every Goal has its
   own deadline, so each has its own ticks. *)
TickGoal(g) ==
  /\ phase = "running" /\ Open(g)
  /\ age' = [age EXCEPT ![g] = @ + 1]
  /\ IF age[g] + 1 >= Deadline
       THEN /\ verdict' = [verdict EXCEPT ![g] = @ \cup {Verdict("nonproof", "deadline", NoWorker, 0)}]
            /\ race' = [race EXCEPT ![g] = Over(@)]
            /\ net' = net \cup Sent(Cancellations({g}))
       ELSE UNCHANGED <<verdict, race, net>>
  /\ UNCHANGED <<phase, stage, solving, heardJoin, fellBack, knownRevoked, submitted, localProof>>
  /\ UNCHANGED <<operator, peers, jobs, workers, environment>>
Tick == \E g \in Goals : TickGoal(g)

(* The final proof.json (R1.5 criterion 14). *)
FinalWrite ==
  /\ phase = "running"
  /\ \A g \in Goals : stage[g] # "unknown" /\ verdict[g] # {}
  /\ phase' = "finished"
  /\ UNCHANGED <<stage, verdict, solving, age, race, heardJoin, fellBack, knownRevoked, submitted, localProof>>
  /\ UNCHANGED <<operator, peers, jobs, workers, net, environment>>

(* Certification is not modelled yet (task 21.4). *)
Certificate == FALSE /\ UNCHANGED vars

--------------------------------------------------------------------------------
(* The Coordinator. *)

\* The Coordinator records this attempt of the Job as running on w.
Recorded(j, w, try) == held[j].st = "running" /\ held[j].w = w /\ held[j].tries = try

JobsOf(w) == {j \in JobIds : held[j].st = "running" /\ held[j].w = w}

(* The Jobs in `js` have failed: each is queued again, until it was reassigned
   Retries times; then the Front_End is told (R1.6 criteria 2 and 3). *)
\* @type: Set($job) => ($job -> $held);
AfterFailure(js) == [j \in JobIds |->
  IF j \notin js THEN held[j]
  ELSE IF held[j].tries <= Retries
    THEN [held[j] EXCEPT !.st = "queued", !.w = NoWorker, !.told = FALSE]
    ELSE [held[j] EXCEPT !.st = "ended", !.w = NoWorker]]
\* @type: Set($job) => Set($msg);
FailureReports(js) == {FailedMsg(j) : j \in {i \in js : held[i].tries > Retries}}

(* The Jobs in `js` are over, and the Workers that run them are told. *)
\* @type: Set($job) => ($job -> $held);
AfterCancel(js) == [j \in JobIds |->
  IF j \in js THEN [held[j] EXCEPT !.st = "ended", !.w = NoWorker] ELSE held[j]]
\* @type: Set($job) => Set($msg);
CancelOrders(js) == {CancelAtMsg(j, held[j].w, held[j].tries) : j \in {i \in js : held[i].st = "running"}}

(* The Front_End connects, or connects again, and learns the incarnation and
   the revocations so far (R1.7 criterion 6). `n` is the number of the join: a
   trace numbers the connections of the Front_End, also one on which no hello
   arrived. *)
FrontEndJoins(n) ==
  /\ up /\ ~session /\ n > joins
  /\ phase = "running" /\ ClusterOn /\ ~fellBack
  /\ session' = TRUE /\ joins' = n
  /\ net' = net \cup {BeatMsg(n)} \cup {RevokedMsg(r[1], r[2]) : r \in revoked}
  /\ UNCHANGED <<up, inc, connected, timedOut, eligible, offer>>
  /\ UNCHANGED <<frontEnd, operator, jobs, workers, environment>>
FrontEndJoined == FrontEndJoins(joins + 1)

(* A Worker connects with an offer. One that is not registered or whose
   credential is revoked is refused (R1.7 criterion 7). What the Coordinator
   records as running there has failed (R1.6 criterion 10); the Worker may
   still run it. *)
WorkerJoined(w, o) ==
  /\ up /\ ~online[w]
  /\ w \in registered /\ <<w, credential[w]>> \notin revoked
  /\ online' = [online EXCEPT ![w] = TRUE]
  /\ connected' = connected \cup {w}
  /\ timedOut' = timedOut \ {w}
  /\ eligible' = IF w \in drained THEN eligible ELSE eligible \cup {w}
  /\ offer' = [offer EXCEPT ![w] = o]
  /\ held' = AfterFailure(JobsOf(w))
  /\ net' = net \cup FailureReports(JobsOf(w))
  /\ UNCHANGED <<up, inc, session, joins, runs, seen, assigned>>
  /\ UNCHANGED <<frontEnd, operator, environment>>

(* A submission that comes while the Session is taken as gone is discarded,
   and remembered as processed: a copy that comes after the Front_End is back
   must not be taken (R1.6 criterion 11). The first hello comes before any
   submission. *)
\* @type: $msg => Bool;
Submit(m) ==
  /\ m.k = "submit" /\ up /\ joins > 0
  /\ net' = net \ {m}
  /\ held' = IF held[m.j].st = "none"
               THEN [held EXCEPT ![m.j].st = IF session THEN "queued" ELSE "ended"]
               ELSE held
  /\ UNCHANGED <<frontEnd, operator, peers, workers, environment, assigned>>

(* The Workers that can run a Job (R1.1 criterion 4, R1.4 criterion 3). *)
Candidates == {w \in eligible : offer[w] \in 1..99}

(* A queued Job goes to an idle one of them, with the limit that its
   Calibration gives (R1.4 criterion 1). *)
CoordinatorAssign(w, j) ==
  /\ up /\ held[j].st = "queued"
  /\ w \in Candidates /\ JobsOf(w) = {}
  /\ held' = [held EXCEPT ![j].st = "running", ![j].w = w, ![j].tries = @ + 1]
  /\ assigned' = [assigned EXCEPT ![j] = @ + 1]
  /\ net' = net \cup {AssignMsg(j, w, held[j].tries + 1, Scale(offer[w], Reference))}
  /\ UNCHANGED <<frontEnd, operator, peers, workers, environment>>

(* No Worker can: the Job stays queued, and the Front_End is told (R1.1
   criterion 7, R1.4 criterion 4). *)
ReportNoWorker(j) ==
  /\ up /\ held[j].st = "queued" /\ ~held[j].told
  /\ Candidates = {}
  /\ held' = [held EXCEPT ![j].told = TRUE]
  /\ net' = net \cup {NoWorkerMsg(j)}
  /\ UNCHANGED <<frontEnd, operator, peers, workers, environment, assigned>>

(* The Front_End cancels a Goal: its Jobs and no others (R1.5 criterion 4). *)
\* @type: $msg => Bool;
CoordinatorCancel(m) ==
  /\ m.k = "cancel" /\ up
  /\ LET js == {j \in JobIds : j[1] = m.j[1] /\ held[j].st \in {"queued", "running"}} IN
       /\ held' = AfterCancel(js)
       /\ net' = (net \ {m}) \cup CancelOrders(js)
  /\ UNCHANGED <<frontEnd, operator, peers, workers, environment, assigned>>

(* A Result goes to the Front_End if the Coordinator records that attempt as
   running on that Worker; any other is discarded. *)
\* @type: $msg => Bool;
Forward(m) ==
  /\ m.k = "result" /\ up
  /\ IF Recorded(m.j, m.w, m.a)
       THEN /\ held' = AfterCancel({m.j})
            /\ net' = (net \ {m}) \cup {[m EXCEPT !.k = "fresult", !.copy = 1]}
       ELSE net' = net \ {m} /\ UNCHANGED held
  /\ UNCHANGED <<frontEnd, operator, peers, workers, environment, assigned>>

(* The Worker could not run the Job: the Job has failed. *)
\* @type: $msg => Bool;
CoordinatorJobNotRun(m) ==
  /\ m.k = "notrun" /\ up
  /\ LET js == {j \in {m.j} : Recorded(j, m.w, m.a)} IN
       /\ held' = AfterFailure(js)
       /\ net' = (net \ {m}) \cup FailureReports(js)
  /\ UNCHANGED <<frontEnd, operator, peers, workers, environment, assigned>>

(* A cancelled report goes to the Front_End (R1.5 criterion 15). *)
\* @type: $msg => Bool;
ForwardCancelled(m) ==
  /\ m.k = "cancelled" /\ up
  /\ held' = IF Recorded(m.j, m.w, m.a) THEN AfterCancel({m.j}) ELSE held
  /\ net' = (net \ {m}) \cup {[m EXCEPT !.k = "fcancelled", !.copy = 1]}
  /\ UNCHANGED <<frontEnd, operator, peers, workers, environment, assigned>>

(* A heartbeat lists a Job that the Coordinator does not record as running on
   that Worker: it is cancelled there, again if need be (R1.6 criterion 17,
   R1.5 criterion 7). A heartbeat that lists no such Job changes nothing. *)
OrphanCancel(w) ==
  /\ up /\ online[w] /\ w \in connected
  /\ runs[w] # NoRun
  /\ ~Recorded(runs[w].j, w, runs[w].a)
  /\ LET m == CancelAtMsg(runs[w].j, w, runs[w].a) IN m \notin net /\ net' = net \cup {m}
  /\ UNCHANGED <<frontEnd, operator, peers, jobs, workers, environment>>

(* A Worker that says it is idle while the Coordinator records a Job there
   gets the assignment again, as a new message: the assignment or what the
   Worker reported was lost. One that runs the Job ignores it. *)
AssignAgain(w) ==
  /\ up /\ online[w] /\ w \in connected
  /\ \E j \in JobsOf(w) :
       LET try == [j |-> j, a |-> held[j].tries] IN
       /\ runs[w] # try
       /\ net' = net \cup {AssignMsg(j, w, held[j].tries, Scale(offer[w], Reference))}
       /\ seen' = [seen EXCEPT ![w] = @ \ {try}]
  /\ UNCHANGED <<frontEnd, operator, peers, jobs, environment, online, runs>>

\* Nothing that the Coordinator and w said about its Job is still under way.
NothingUnderWay(w) == \A m \in net :
  ~(m.k \in {"assign", "result", "notrun", "cancelled"} /\ m.w = w /\ m.j \in JobsOf(w))

(* Silence of a Worker (R1.6 criterion 1). Its connection is closed. *)
HeartbeatTimeout(w) ==
  /\ up /\ w \in connected \ timedOut
  /\ IF online[w] THEN faults < MaxFaults /\ faults' = faults + 1 ELSE UNCHANGED faults
  /\ timedOut' = timedOut \cup {w}
  /\ eligible' = eligible \ {w}
  /\ online' = [online EXCEPT ![w] = FALSE]
  /\ held' = AfterFailure(JobsOf(w))
  /\ net' = net \cup FailureReports(JobsOf(w))
  /\ UNCHANGED <<up, inc, session, joins, connected, offer, runs, seen, assigned, commands>>
  /\ UNCHANGED <<frontEnd, operator>>

(* Silence of the Front_End (R1.6 criterion 16). *)
SessionSilent ==
  /\ up /\ session
  /\ IF phase = "running" /\ ~fellBack
       THEN faults < MaxFaults /\ faults' = faults + 1 ELSE UNCHANGED faults
  /\ session' = FALSE
  /\ LET js == {j \in JobIds : held[j].st \in {"queued", "running"}} IN
       /\ held' = AfterCancel(js)
       /\ net' = net \cup CancelOrders(js)
  /\ UNCHANGED <<up, inc, joins, connected, timedOut, eligible, offer, assigned, commands>>
  /\ UNCHANGED <<frontEnd, operator, workers>>

--------------------------------------------------------------------------------
(* The operator (R1.7). Only commands that change something are steps. *)

Command == up /\ commands < MaxCommands /\ commands' = commands + 1 /\ UNCHANGED faults

(* A Worker registry that lists one more Worker, or a new credential for one
   whose credential was revoked, with which it has to connect (criterion 1). A
   drain holds on. *)
RegistryLists(w) ==
  /\ Command
  /\ w \notin registered \/ <<w, credential[w]>> \in revoked
  /\ registered' = registered \cup {w}
  /\ credential' = [credential EXCEPT ![w] = IF <<w, @>> \in revoked THEN @ + 1 ELSE @]
  /\ UNCHANGED <<revoked, drained, up, inc, session, joins, connected, timedOut, eligible, offer, net>>
  /\ UNCHANGED <<frontEnd, jobs, workers>>

(* Registering ends a drain (OQ-N32). *)
Register(w) ==
  /\ Command
  /\ w \in registered \cap drained
  /\ drained' = drained \ {w}
  /\ eligible' = IF w \in connected \ timedOut THEN eligible \cup {w} ELSE eligible
  /\ UNCHANGED <<registered, credential, revoked, up, inc, session, joins, connected, timedOut, offer, net>>
  /\ UNCHANGED <<frontEnd, jobs, workers>>

(* Draining lets the Worker's Jobs run (criteria 3 and 4). *)
Drain(w) ==
  /\ Command
  /\ w \in registered \ drained
  /\ drained' = drained \cup {w}
  /\ eligible' = eligible \ {w}
  /\ UNCHANGED <<registered, credential, revoked, up, inc, session, joins, connected, timedOut, offer, net>>
  /\ UNCHANGED <<frontEnd, jobs, workers>>

(* Revoking fails them (criterion 5), and the Front_End is told. *)
Revoke(w) ==
  /\ Command
  /\ w \in registered /\ <<w, credential[w]>> \notin revoked
  /\ revoked' = revoked \cup {<<w, credential[w]>>}
  /\ connected' = connected \ {w}
  /\ timedOut' = timedOut \ {w}
  /\ eligible' = eligible \ {w}
  /\ offer' = [offer EXCEPT ![w] = NotOffered]
  /\ online' = [online EXCEPT ![w] = FALSE]
  /\ held' = AfterFailure(JobsOf(w))
  /\ net' = net \cup FailureReports(JobsOf(w))
              \cup (IF session THEN {RevokedMsg(w, credential[w])} ELSE {})
  /\ UNCHANGED <<registered, credential, drained, up, inc, session, joins, runs, seen, assigned>>
  /\ UNCHANGED frontEnd

--------------------------------------------------------------------------------
(* The Workers. A Worker runs one Job; a new assignment replaces it. *)

\* What a Worker sends is lost when it has no connection.
\* @type: (WORKER, $msg) => Set($msg);
Report(w, m) == IF up /\ online[w] THEN {m} ELSE {}

\* @type: $msg => Bool;
WorkerAssign(m) ==
  /\ m.k = "assign"
  /\ net' = net \ {m}
  /\ LET new == [j |-> m.j, a |-> m.a] IN
       IF new \in seen[m.w]
         THEN UNCHANGED <<runs, seen>>   \* a copy (R1.6 criterion 12)
         ELSE /\ runs' = [runs EXCEPT ![m.w] = new]
              /\ seen' = [seen EXCEPT ![m.w] = @ \cup {new}]
  /\ UNCHANGED <<frontEnd, operator, peers, jobs, environment, online>>

(* A running Job is stopped and reported as cancelled (R1.5 criterion 5). For
   any other the Worker changes nothing (criterion 6); its not-running report
   changes nothing at the Coordinator either, so it is not put into the net. *)
\* @type: $msg => Bool;
WorkerCancel(m) ==
  /\ m.k = "cancelat"
  /\ IF runs[m.w] = [j |-> m.j, a |-> m.a]
       THEN /\ runs' = [runs EXCEPT ![m.w] = NoRun]
            /\ net' = (net \ {m}) \cup Report(m.w, Msg("cancelled", m.j, m.w, m.a, 0, ""))
       ELSE net' = net \ {m} /\ UNCHANGED runs
  /\ UNCHANGED <<frontEnd, operator, peers, jobs, environment, online, seen>>

(* The solver ends, by itself or at its limit; the Worker signs the answer. *)
WorkerLocalExit(w, x) ==
  /\ runs[w] # NoRun
  /\ runs' = [runs EXCEPT ![w] = NoRun]
  /\ net' = net \cup Report(w, Msg("result", runs[w].j, w, runs[w].a, credential[w], x))
  /\ UNCHANGED <<frontEnd, operator, peers, jobs, environment, online, seen>>

--------------------------------------------------------------------------------
(* Faults (R1.6). *)

Fault == faults < MaxFaults /\ faults' = faults + 1 /\ UNCHANGED commands

(* Losing one of two copies is as if there had been one, so the original is
   lost only when it is alone. *)
\* @type: $msg => Bool;
Lose(m) ==
  /\ Fault /\ net' = net \ {m}
  /\ m.copy = 2 \/ [m EXCEPT !.copy = 2] \notin net
  /\ UNCHANGED <<frontEnd, operator, peers, jobs, workers>>

\* @type: $msg => Bool;
Duplicate(m) ==
  /\ Fault /\ m.copy = 1 /\ [m EXCEPT !.copy = 2] \notin net
  /\ net' = net \cup {[m EXCEPT !.copy = 2]}
  /\ UNCHANGED <<frontEnd, operator, peers, jobs, workers>>

(* The Worker stops and forgets everything. If it never connects again, this
   is its end. *)
WorkerCrash(w) ==
  /\ Fault /\ online[w]
  /\ online' = [online EXCEPT ![w] = FALSE]
  /\ runs' = [runs EXCEPT ![w] = NoRun]
  /\ seen' = [seen EXCEPT ![w] = {}]
  /\ UNCHANGED <<frontEnd, operator, peers, jobs, net>>

(* The Worker loses its connection and goes on with its Job. *)
WorkerDisconnected(w) ==
  /\ Fault /\ online[w]
  /\ online' = [online EXCEPT ![w] = FALSE]
  /\ UNCHANGED <<frontEnd, operator, peers, jobs, net, runs, seen>>

(* The Worker cannot start the solver of its Job. *)
WorkerJobNotRun(w) ==
  /\ Fault /\ runs[w] # NoRun
  /\ runs' = [runs EXCEPT ![w] = NoRun]
  /\ net' = net \cup Report(w, Msg("notrun", runs[w].j, w, runs[w].a, 0, ""))
  /\ UNCHANGED <<frontEnd, operator, peers, jobs, online, seen>>

(* The Coordinator stops: peers and Jobs are forgotten. The registry, the
   revocations and the drained Workers are kept (R1.7 criterion 3: until the
   operator registers the Worker again). *)
CoordinatorCrash ==
  /\ Fault /\ up
  /\ up' = FALSE
  /\ session' = FALSE /\ connected' = {} /\ timedOut' = {} /\ eligible' = {}
  /\ offer' = [w \in Workers |-> NotOffered]
  /\ held' = [j \in JobIds |-> [st |-> "none", w |-> NoWorker, tries |-> 0, told |-> FALSE]]
  /\ online' = [w \in Workers |-> FALSE]
  /\ net' = {m \in net : m.k \in ToWorker}
  /\ UNCHANGED <<inc, joins, runs, seen, assigned>>
  /\ UNCHANGED <<frontEnd, operator>>

(* It starts again with a new incarnation, or never. *)
CoordinatorRestart ==
  /\ ~up /\ inc < MaxIncarnation
  /\ up' = TRUE /\ inc' = inc + 1
  /\ UNCHANGED <<session, joins, connected, timedOut, eligible, offer>>
  /\ UNCHANGED <<frontEnd, operator, jobs, workers, net, environment>>

--------------------------------------------------------------------------------
(* The actions that carry the remaining names of TlaAction. *)

(* A Front_End that has finished takes nothing more. The other discards are
   branches of the step that receives the message. *)
Discard ==
  /\ phase = "finished"
  /\ \E m \in net : m.k \in ToFrontEnd /\ net' = net \ {m}
  /\ UNCHANGED <<frontEnd, operator, peers, jobs, workers, environment>>

LocalExit ==
  \/ \E g \in Goals : FrontEndLocalExit(g)
  \/ \E w \in Workers, x \in {"proof", "noproof"} : WorkerLocalExit(w, x)

Assign ==
  \/ \E w \in Workers, j \in JobIds : CoordinatorAssign(w, j)
  \/ \E j \in JobIds : ReportNoWorker(j)
  \/ \E m \in net : WorkerAssign(m)

CancelReceipt == \E m \in net : CoordinatorCancel(m) \/ ForwardCancelled(m) \/ WorkerCancel(m)
CancelCall == CancelReceipt \/ \E g \in Goals : Withdraw(g)

JobNotRun ==
  \/ \E m \in net : CoordinatorJobNotRun(m)
  \/ \E w \in Workers : WorkerJobNotRun(w)

Heartbeat == \E w \in Workers : OrphanCancel(w) \/ (NothingUnderWay(w) /\ AssignAgain(w))

PeerLost ==
  \/ \E w \in Workers : HeartbeatTimeout(w) \/ WorkerDisconnected(w)
  \/ SessionSilent

Operator == \E w \in Workers : Register(w) \/ Drain(w) \/ Revoke(w)

Registry == \E w \in Workers : RegistryLists(w)

(* Every receipt by the Front_End: RemoteResult, and its steps of the names
   JobNotRun, ClusterJoined and Operator. *)
FrontEndReceipt == \E m \in net : FrontEndReceives(m, net \ {m})

Faults ==
  \/ \E m \in net : Lose(m) \/ Duplicate(m)
  \/ \E w \in Workers : WorkerCrash(w)
  \/ CoordinatorCrash \/ CoordinatorRestart

Init ==
  /\ phase = "idle"
  /\ stage = [g \in Goals |-> "unknown"]
  /\ verdict = [g \in Goals |-> {}]
  /\ solving = [g \in Goals |-> FALSE]
  /\ age = [g \in Goals |-> 0]
  /\ race = [g \in Goals |-> [n |-> 0, st |-> "none"]]
  /\ heardJoin = 0 /\ fellBack = FALSE /\ knownRevoked = {}
  /\ up = TRUE /\ inc = 1 /\ session = FALSE /\ joins = 0
  /\ registered = Registered
  /\ credential = [w \in Workers |-> 1]
  /\ revoked = {} /\ drained = {} /\ connected = {} /\ timedOut = {} /\ eligible = {}
  /\ offer = [w \in Workers |-> NotOffered]
  /\ held = [j \in JobIds |-> [st |-> "none", w |-> NoWorker, tries |-> 0, told |-> FALSE]]
  /\ online = [w \in Workers |-> FALSE]
  /\ runs = [w \in Workers |-> NoRun]
  /\ seen = [w \in Workers |-> {}]
  /\ net = {} /\ faults = 0 /\ commands = 0
  /\ submitted = {}
  /\ localProof = [g \in Goals |-> "none"]
  /\ assigned = [j \in JobIds |-> 0]

Next ==
  \/ SessionStart
  \/ \E g \in Goals : GoalAnnounced(g) \/ CacheHit(g) \/ ProverCall(g) \/ PrintFacts(g)
  \/ LocalExit \/ FrontEndReceipt \/ Inject \/ ClusterLost \/ Tick \/ FinalWrite \/ Certificate
  \/ FrontEndJoined
  \/ \E w \in Workers, o \in Offers : WorkerJoined(w, o)
  \/ \E m \in net : Submit(m) \/ Forward(m)
  \/ Assign \/ CancelCall \/ JobNotRun \/ Heartbeat \/ PeerLost \/ Operator \/ Registry \/ Discard
  \/ Faults

Spec == Init /\ [][Next]_vars

--------------------------------------------------------------------------------
(* Safety: invariants (Properties 4, 6 and 8). *)

TypeOK ==
  /\ phase \in {"idle", "running", "finished"}
  /\ \A g \in Goals :
       /\ stage[g] \in {"unknown", "announced", "fast", "local", "escalated"}
       /\ age[g] \in 0..Deadline
       /\ race[g].n \in 0..MaxJobs /\ race[g].st \in {"none", "new", "open", "ended"}
  /\ heardJoin \in 0..joins \/ Hostile
  /\ connected \subseteq Workers /\ eligible \subseteq connected /\ timedOut \subseteq connected
  /\ \A j \in JobIds :
       /\ held[j].st \in {"none", "queued", "running", "ended"}
       /\ (held[j].st = "running") = (held[j].w # NoWorker)
  /\ \A w \in Workers : runs[w] = NoRun \/ runs[w].j \in JobIds
  /\ faults \in 0..MaxFaults /\ commands \in 0..MaxCommands

(* P1.5.1. *)
AtMostOneVerdict == \A g \in Goals : Cardinality(verdict[g]) <= 1

(* P1.5.2. *)
NoLostGoals == phase = "finished" =>
  \A g \in Goals : stage[g] # "unknown" /\ Cardinality(verdict[g]) = 1

(* P1.5.10: a proof label outside a Race is the Verdict from that step on. *)
NonRaceProofRecorded == \A g \in Goals :
  localProof[g] # "none" => \E v \in verdict[g] : v.label = "proved" /\ v.src = localProof[g]

(* P1.2.1, P1.2.2 and P1.2.3. *)
NoEscalationAfterLocalProof == \A g \in Goals : localProof[g] = "fast" => g \notin submitted
CacheHitStaysLocal == \A g \in Goals : localProof[g] = "cache" => g \notin submitted /\ ~solving[g]
FastPassBeforeSubmission == \A g \in submitted :
  stage[g] = "escalated" /\ localProof[g] \notin {"fast", "cache"}

(* P1.7.3. *)
EligibleIsDefined ==
  eligible = {w \in registered : /\ w \in connected /\ <<w, credential[w]>> \notin revoked
                                 /\ w \notin drained /\ w \notin timedOut}

(* P1.6.4. *)
AttemptBound == \A j \in JobIds : assigned[j] <= 1 + Retries

(* P1.5.7, the safety half: a Goal whose deadline has come has its Verdict. *)
BoundedVerdict == \A g \in Goals : stage[g] = "escalated" /\ age[g] >= Deadline => verdict[g] # {}

(* A Worker has one Job, and none that runs is queued as well. *)
OneJobPerWorker == \A w \in Workers : Cardinality(JobsOf(w)) <= 1

--------------------------------------------------------------------------------
(* Safety: what single steps do. `<Name>Step` is the property of one step, which
   Apalache checks as an action invariant. *)

(* P1.5.6. *)
VerdictStableStep == \A g \in Goals : verdict[g] # {} => verdict'[g] = verdict[g]
VerdictStable == [][VerdictStableStep]_vars

NewlyRunning(w, j) == held'[j].st = "running" /\ held'[j].w = w
                        /\ ~(held[j].st = "running" /\ held[j].w = w)

(* P1.1.2, P1.4.1, P1.4.2, P1.7.1 and P1.6.5: whom a Job is given to, and with
   what limit. It is said with the operator's sets, not with `eligible`. *)
AssignmentsAllowedStep == \A w \in Workers, j \in JobIds : NewlyRunning(w, j) =>
  /\ w \in registered /\ w \in connected /\ w \notin drained /\ w \notin timedOut
  /\ <<w, credential[w]>> \notin revoked
  /\ offer[w] \notin {NotOffered, Unlisted, Uncalibrated}
  /\ \E m \in net' : m.k = "assign" /\ m.j = j /\ m.w = w /\ m.l = offer[w] * Reference
AssignmentsAllowed == [][AssignmentsAllowedStep]_vars

(* P1.1.7 and P1.4.6: a Job that no Worker can run stays queued; it leaves the
   queue only when it is cancelled, or its Session or the Coordinator goes. *)
UnassignableStaysQueuedStep == \A j \in JobIds :
  (held[j].st = "queued" /\ held'[j].st # "queued" /\ up' /\ session')
     => \/ \E w \in Candidates : NewlyRunning(w, j)
        \/ \E m \in net : m.k = "cancel" /\ m.j[1] = j[1] /\ m \notin net'
UnassignableStaysQueued == [][UnassignableStaysQueuedStep]_vars

(* P1.6.5, P1.6.11 and P1.7.5: a timeout, a reconnection and a revocation fail
   the Jobs of the Worker. *)
LossFailsJobsStep == \A w \in Workers :
  \/ w \in timedOut' \ timedOut
  \/ online'[w] /\ ~online[w]
  \/ <<w, credential[w]>> \in revoked' \ revoked
  => \A j \in JobsOf(w) : held'[j].st = "queued" \/ (held'[j].st = "ended" /\ FailedMsg(j) \in net')
LossFailsJobs == [][LossFailsJobsStep]_vars

(* P1.7.4: a drain takes no Job from a Worker. *)
DrainKeepsJobsStep == drained' # drained => \A j \in JobIds :
  held[j].st = "running" => held'[j] = held[j]
DrainKeepsJobs == [][DrainKeepsJobsStep]_vars

(* P1.7.9: no offer is recorded for a Worker that must be refused. *)
RefusedRecordsNothingStep == \A w \in Workers :
  (w \notin registered \/ <<w, credential[w]>> \in revoked)
     => offer'[w] \in {offer[w], NotOffered} /\ (w \in connected' => w \in connected)
RefusedRecordsNothing == [][RefusedRecordsNothingStep]_vars

(* P1.7.2. *)
RevokedNeverDecidesStep == \A g \in Goals : \A v \in verdict'[g] \ verdict[g] :
  v.src = "cluster" => <<v.w, v.c>> \notin knownRevoked
RevokedNeverDecides == [][RevokedNeverDecidesStep]_vars

(* P1.5.12: a cancellation ends Jobs of its Goal alone. *)
CancelIsolatedStep == \A m \in net : (m.k = "cancel" /\ m \notin net' /\ up' /\ faults' = faults) =>
  \A j \in JobIds : held'[j] # held[j] => j[1] = m.j[1]
CancelIsolated == [][CancelIsolatedStep]_vars

(* P1.5.13: a cancelled report reaches the Front_End's side of the net. *)
CancelledForwardedStep == \A m \in net : (m.k = "cancelled" /\ m \notin net' /\ up' /\ faults' = faults) =>
  [m EXCEPT !.k = "fcancelled", !.copy = 1] \in net'
CancelledForwarded == [][CancelledForwardedStep]_vars

(* P1.6.10: no Job of a Session that is taken as gone stays. *)
SilentSessionDroppedStep == (session /\ ~session' /\ up') => \A j \in JobIds :
  /\ held'[j].st \notin {"queued", "running"}
  /\ held[j].st = "running" => CancelAtMsg(j, held[j].w, held[j].tries) \in net'
SilentSessionDropped == [][SilentSessionDroppedStep]_vars

(* P1.6.2 and P1.6.8, Property 4: the second copy of a message changes nothing
   but the net, and what its receiver answers. *)
CopyChangesNothingStep == \A m \in net : (m.copy = 2 /\ m \notin net' /\ up' /\ faults' = faults
                                           /\ [m EXCEPT !.copy = 1] \notin net) =>
  /\ m.k \in {"submit", "result", "notrun", "fresult", "ffailed"} => UNCHANGED <<verdict, race, held, solving>>
  \* A Worker that crashed in between has forgotten the first copy.
  /\ (m.k = "assign" /\ [j |-> m.j, a |-> m.a] \in seen[m.w]) => UNCHANGED runs
CopyChangesNothing == [][CopyChangesNothingStep]_vars

(* R1.1 criterion 5 and P1.6.6: the switch is final, and nothing is submitted
   after it. *)
FallbackFinalStep == fellBack => fellBack' /\ submitted' = submitted
                                /\ \A g \in Goals : race'[g].st = "open" => race[g].st = "open"
FallbackFinal == [][FallbackFinalStep]_vars

(* P1.6.6: with the option `local` every open Goal has a local run right after
   the switch; with `unresolved` none is open. *)
FallbackCovers == fellBack =>
  \A g \in Goals : Open(g) => Fallback = "local" /\ solving[g]

(* P1.6.7: a new incarnation, like every join after the first, gives each open
   Job a replacement with an identifier of its own. *)
ReplacedAfterRestartStep == (heardJoin' # heardJoin /\ JoinedAnew(heardJoin')) =>
  \A g \in Goals : (Open(g) /\ race[g].st = "open" /\ race[g].n < MaxJobs)
     => race'[g] = [n |-> race[g].n + 1, st |-> "new"]
ReplacedAfterRestart == [][ReplacedAfterRestartStep]_vars

(* R1.1 criterion 8 and P1.1.4: without the cluster option nothing is sent. *)
OffMeansLocal == ~ClusterOn => submitted = {} /\ net = {} /\ ~session

--------------------------------------------------------------------------------
(* Liveness (Property 9). Each assumption is a weak fairness of the steps that
   it is about: F1 messages arrive, F2 the Workers' solvers end, F3 the
   Front_End's clock runs, F4 the Coordinator follows its specification. The
   Front_End's own steps go with F3. None of them makes a Worker connect, a
   lost message come back or a stopped Coordinator start again. *)

FrontEndSteps ==
  /\ WF_vars(SessionStart)
  /\ \A g \in Goals :
       /\ WF_vars(GoalAnnounced(g))
       /\ WF_vars(CacheHit(g) \/ ProverCall(g))
       /\ WF_vars(FrontEndLocalExit(g))
       /\ WF_vars(PrintFacts(g))
  /\ WF_vars(~up /\ ClusterLost)
  /\ WF_vars(FinalWrite)

F1 == WF_vars(FrontEndReceipt \/ CancelReceipt \/ Discard
                \/ \E m \in net : \/ Submit(m) \/ Forward(m)
                                  \/ CoordinatorJobNotRun(m) \/ WorkerAssign(m))
F2 == \A w \in Workers : WF_vars(\E x \in {"proof", "noproof"} : WorkerLocalExit(w, x))
F3 == \A g \in Goals : WF_vars(TickGoal(g))
F4 ==
  /\ WF_vars(FrontEndJoined)
  /\ WF_vars((\E w \in Workers, j \in JobIds : CoordinatorAssign(w, j)) \/ \E j \in JobIds : ReportNoWorker(j))
  /\ WF_vars(Heartbeat)
  /\ \A w \in Workers : WF_vars(~online[w] /\ HeartbeatTimeout(w))
  /\ WF_vars((phase = "finished" \/ fellBack) /\ SessionSilent)

Live     == Spec /\ FrontEndSteps /\ F1 /\ F2 /\ F3 /\ F4
(* The Front_End and its clock alone: nothing is assumed of the others. *)
LiveF3   == Spec /\ FrontEndSteps /\ F3
(* The Front_End without its clock: what is decided before any deadline. *)
LiveNoF3 == Spec /\ FrontEndSteps /\ F1 /\ F2 /\ F4
(* Solvers that never end: only a cancellation stops a Job. *)
LiveNoF2 == Spec /\ FrontEndSteps /\ F1 /\ F3 /\ F4

(* P1.5.3 and P1.6.1. *)
EventualVerdict == \A g \in Goals : (stage[g] # "unknown") ~> (verdict[g] # {})
SessionEnds     == <>(phase = "finished")

(* P1.5.4: the Jobs of a Goal with a Verdict stop, at the Coordinator and on
   the Workers. *)
JobsStop == \A j \in JobIds :
  LET active == held[j].st \in {"queued", "running"} \/ \E w \in Workers : runs[w].j = j
  IN (verdict[j[1]] # {} /\ active) ~> ~active

(* P1.6.14 and R1.5 criterion 7: a connected Worker does not go on with an
   attempt that the Coordinator does not record there, also when the first
   cancellation is lost. Checked without F2. *)
OrphansStop == \A w \in Workers, j \in JobIds, try \in 1..(1 + Retries) :
  LET orphan == /\ runs[w] = [j |-> j, a |-> try] /\ online[w] /\ w \in connected
                /\ ~Recorded(j, w, try)
  IN orphan ~> ~orphan

(* P1.5.14: so do its local runs. *)
LocalRunsStop == \A g \in Goals : (verdict[g] # {} /\ solving[g]) ~> ~solving[g]

(* P1.5.7, the liveness half. *)
EscalatedGetsVerdict == \A g \in Goals : (stage[g] = "escalated") ~> (verdict[g] # {})

(* P1.1.1: once the Front_End is connected, every Escalated_Goal is submitted,
   unless it has its Verdict or the Front_End falls back first. P1.6.7: so is
   every replacement Job. *)
SubmittedWhenConnected == \A g \in Goals :
  (Open(g) /\ race[g].st = "new" /\ ~fellBack)
     ~> (race[g].st = "open" \/ verdict[g] # {} \/ fellBack)

(* Without faults the Cluster decides every Escalated_Goal before any deadline;
   checked without the clock. This includes a Goal whose Result the Front_End
   refuses because the revocation of the Worker overtook it: that ends the Job
   (R2.2 criterion 24). *)
ClusterDecides == \A g \in Goals : (stage[g] = "escalated") ~> (verdict[g] # {})

(* P1.1.5 and P1.6.6: after the switch the fallback decides every
   Escalated_Goal. Checked without the clock, so no deadline helps. *)
FallbackDecides == \A g \in Goals : (fellBack /\ stage[g] = "escalated") ~> (verdict[g] # {})

(* P1.1.4: without the cluster option local runs decide. *)
LocalDecides == \A g \in Goals : (~ClusterOn /\ stage[g] = "escalated") ~> (verdict[g] # {})

(* A Coordinator that is gone for good makes the Front_End fall back or finish,
   without the clock. *)
DeadCoordinatorLeft == (~up /\ inc = MaxIncarnation) ~> (fellBack \/ phase = "finished" \/ ~ClusterOn)
================================================================================

-------------------------------- MODULE Cluster --------------------------------
(* The Coordinator's protocol: joining, queueing, assignment, cancellation,
   failed assignments and the reassignment of their Jobs, and the operator's
   commands. This is the model of the dp-core Coordinator machine
   (crates/dp-core/src/coord.rs); the actions have the names that the
   machine's steps carry in their trace records.

   Trace validation (R1.5 criterion 10): `trace_check.py` turns a trace of
   the Coordinator's shell into a behaviour and has TLC check that it is a
   behaviour of this specification.

   What the model leaves out: time. A peer is lost when the machine says so
   (a closed connection or a silence); heartbeats change nothing here. Nor
   does it have the copies of messages, which the machine discards, and the
   cancelled Jobs that a Worker has yet to stop. The soundness of labels is
   not this model's subject: see Acceptance.tla. The protocol that the
   requirements ask for, with the Front_End, the Workers and the network, is
   Coordinator.tla. *)
EXTENDS Naturals, FiniteSets

CONSTANTS
  Peers,     \* connections
  Ids,       \* Worker identities, which outlive their connections
  Jobs,      \* Job identifiers
  Binaries,  \* solver binaries, each of one prover
  Retries,   \* how often a Job is given to a Worker again after a failure
  None       \* no Job

VARIABLES
  frontEnds,   \* the connected Front_Ends
  workers,     \* the connected Workers
  ident,       \* worker -> its identity
  offers,      \* worker -> the binaries that it offers with a Calibration
  busy,        \* worker -> the Job that it runs, or None
  drained,     \* the identities drained since they were registered
  revoked,     \* the identities whose credential is revoked
  queue,       \* the Jobs that wait for a Worker
  owner,       \* held Job -> the Front_End that submitted it
  listed,      \* held Job -> the binaries that the Lock_File lists for it
  failures     \* held Job -> how many assignments of it failed

vars == <<frontEnds, workers, ident, offers, busy, drained, revoked, queue, owner, listed, failures>>
jobs == <<owner, listed>>

Running == {busy[w] : w \in workers} \ {None}
Held    == queue \cup Running

AnyId == CHOOSE d \in Ids : TRUE

(* The Worker may be given the Job (R1.7 criterion 2, R1.1 criterion 4, R1.4
   criterion 3): it is not drained, and it offers a listed binary. *)
CanRun(w, j) == ident[w] \notin drained /\ offers[w] \cap listed[j] # {}

Init ==
  /\ frontEnds = {} /\ workers = {} /\ queue = {} /\ drained = {} /\ revoked = {}
  /\ ident = [p \in Peers |-> AnyId]
  /\ offers = [p \in Peers |-> {}]
  /\ busy = [p \in Peers |-> None]
  /\ owner = [j \in Jobs |-> CHOOSE p \in Peers : TRUE]
  /\ listed = [j \in Jobs |-> {}]
  /\ failures = [j \in Jobs |-> 0]

FrontEndJoined(p) ==
  /\ p \notin frontEnds \cup workers
  /\ frontEnds' = frontEnds \cup {p}
  /\ UNCHANGED <<workers, ident, offers, busy, drained, revoked, queue, jobs, failures>>

(* A Worker joins, or a connected Worker replaces its offer. An identity has
   one connection: when it joins on another one, the old one is lost first
   (WorkerLost). A revoked identity does not join. A drain stays. *)
WorkerJoined(p, d, os) ==
  /\ p \notin frontEnds /\ d \notin revoked
  /\ \A w \in workers : w = p <=> ident[w] = d
  /\ workers' = workers \cup {p}
  /\ ident' = [ident EXCEPT ![p] = d]
  /\ offers' = [offers EXCEPT ![p] = os]
  /\ UNCHANGED <<frontEnds, busy, drained, revoked, queue, jobs, failures>>

(* The operator drains a Worker, connected or not: it gets no new Job until
   the operator registers it again (R1.7 criterion 3). *)
Drain(d) ==
  /\ drained' = drained \cup {d}
  /\ UNCHANGED <<frontEnds, workers, ident, offers, busy, revoked, queue, jobs, failures>>

Register(d) ==
  /\ drained' = drained \ {d}
  /\ UNCHANGED <<frontEnds, workers, ident, offers, busy, revoked, queue, jobs, failures>>

(* The operator revokes the credential of a Worker, whose connection is lost
   first. Removing a Worker is only that loss. *)
Revoke(d) ==
  /\ \A w \in workers : ident[w] # d
  /\ revoked' = revoked \cup {d}
  /\ UNCHANGED <<frontEnds, workers, ident, offers, busy, drained, queue, jobs, failures>>

(* Only a Front_End submits, and a Job is held once. *)
Submit(p, j, bs) ==
  /\ p \in frontEnds /\ j \notin Held
  /\ queue' = queue \cup {j}
  /\ owner' = [owner EXCEPT ![j] = p]
  /\ listed' = [listed EXCEPT ![j] = bs]
  /\ failures' = [failures EXCEPT ![j] = 0]
  /\ UNCHANGED <<frontEnds, workers, ident, offers, busy, drained, revoked>>

(* A queued Job goes to an idle Worker that can run it. The machine also
   sends an assignment again to a Worker that already has it. *)
Assign(w, j) ==
  /\ w \in workers
  /\ \/ /\ j \in queue /\ busy[w] = None /\ CanRun(w, j)
        /\ queue' = queue \ {j}
        /\ busy' = [busy EXCEPT ![w] = j]
     \/ /\ busy[w] = j
        /\ UNCHANGED <<queue, busy>>
  /\ UNCHANGED <<frontEnds, workers, ident, offers, drained, revoked, jobs, failures>>

(* No connected Worker can run a queued Job. Its Front_End is told, and the
   Job stays in the queue (R1.1 criterion 7, R1.4 criterion 4). *)
NoEligible(j) ==
  /\ j \in queue
  /\ \A w \in workers : ~CanRun(w, j)
  /\ UNCHANGED vars

(* A Front_End cancels one of its Jobs, queued or running. *)
CancelCall(p, j) ==
  /\ p \in frontEnds
  /\ queue' = IF owner[j] = p THEN queue \ {j} ELSE queue
  /\ busy' = [w \in Peers |-> IF busy[w] = j /\ j # None /\ owner[j] = p THEN None ELSE busy[w]]
  /\ UNCHANGED <<frontEnds, workers, ident, offers, drained, revoked, jobs, failures>>

(* The Worker that runs a Job sends its Result, which goes to the Job's
   Front_End unread. *)
Forward(w, j) ==
  /\ w \in workers /\ j # None /\ busy[w] = j
  /\ busy' = [busy EXCEPT ![w] = None]
  /\ UNCHANGED <<frontEnds, workers, ident, offers, drained, revoked, queue, jobs, failures>>

(* An assignment of j failed (R1.6 criteria 2 and 3). The Job waits for
   another assignment, until the retry limit; then it is dropped, and the
   Front_End is told. *)
Failed(j) ==
  IF j # None /\ failures[j] < Retries
    THEN /\ queue' = queue \cup {j}
         /\ failures' = [failures EXCEPT ![j] = failures[j] + 1]
    ELSE UNCHANGED <<queue, failures>>

(* A Worker reports that it did not run its Job to the end. *)
JobNotRun(w, j) ==
  /\ w \in workers /\ j # None /\ busy[w] = j
  /\ busy' = [busy EXCEPT ![w] = None]
  /\ Failed(j)
  /\ UNCHANGED <<frontEnds, workers, ident, offers, drained, revoked, jobs>>

(* A Worker is lost, and with it the assignment that it had. *)
WorkerLost(p) ==
  /\ p \in workers
  /\ workers' = workers \ {p}
  /\ ident' = [ident EXCEPT ![p] = AnyId]
  /\ offers' = [offers EXCEPT ![p] = {}]
  /\ busy' = [busy EXCEPT ![p] = None]
  /\ Failed(busy[p])
  /\ UNCHANGED <<frontEnds, drained, revoked, jobs>>

(* A Front_End is lost: its queued Jobs go, its running Jobs are cancelled. *)
FrontEndLost(p) ==
  /\ p \in frontEnds
  /\ frontEnds' = frontEnds \ {p}
  /\ queue' = {j \in queue : owner[j] # p}
  /\ busy' = [w \in Peers |-> IF busy[w] # None /\ owner[busy[w]] = p THEN None ELSE busy[w]]
  /\ UNCHANGED <<workers, ident, offers, drained, revoked, jobs, failures>>

PeerLost(p) == WorkerLost(p) \/ FrontEndLost(p)

(* The Coordinator stops and starts again: it has no peer and holds no Job.
   It keeps the drains and the revocations on disk. Whoever was connected
   joins again as a new peer; a Job that a Worker was running is not held
   any more, and its Front_End runs the call itself. *)
Restart ==
  /\ frontEnds' = {} /\ workers' = {} /\ queue' = {}
  /\ ident' = [p \in Peers |-> AnyId]
  /\ offers' = [p \in Peers |-> {}]
  /\ busy' = [p \in Peers |-> None]
  /\ UNCHANGED <<drained, revoked, jobs, failures>>

Next ==
  \/ \E p \in Peers : FrontEndJoined(p) \/ PeerLost(p)
  \/ \E d \in Ids : Drain(d) \/ Register(d) \/ Revoke(d)
  \/ \E p \in Peers, d \in Ids, os \in SUBSET Binaries : WorkerJoined(p, d, os)
  \/ \E p \in Peers, j \in Jobs, bs \in SUBSET Binaries : Submit(p, j, bs)
  \/ \E p \in Peers, j \in Jobs : Assign(p, j) \/ CancelCall(p, j) \/ Forward(p, j) \/ JobNotRun(p, j)
  \/ \E j \in Jobs : NoEligible(j)
  \/ Restart

Spec == Init /\ [][Next]_vars

--------------------------------------------------------------------------------
TypeOK ==
  /\ frontEnds \subseteq Peers /\ workers \subseteq Peers
  /\ frontEnds \cap workers = {}
  /\ ident \in [Peers -> Ids]
  /\ drained \subseteq Ids /\ revoked \subseteq Ids
  /\ queue \subseteq Jobs
  /\ busy \in [Peers -> Jobs \cup {None}]
  /\ failures \in [Jobs -> 0..Retries]

(* A Job is in one place: queued, or with exactly one Worker. *)
OnePlace ==
  /\ queue \cap Running = {}
  /\ \A v, w \in workers : (v # w /\ busy[v] # None) => busy[v] # busy[w]

(* Only a connected Worker runs a Job. *)
OnlyWorkersRun == \A p \in Peers : busy[p] # None => p \in workers

(* A Worker identity has one connection, and a revoked one has none (R1.6
   criterion 10, R1.7 criterion 5). *)
OneConnection == \A v, w \in workers : ident[v] = ident[w] => v = w
RevokedGone   == \A w \in workers : ident[w] \notin revoked

(* The Coordinator holds Jobs of connected Front_Ends only (R1.5
   criterion 15): what a lost Front_End submitted is gone. *)
NoOrphans == \A j \in Held : owner[j] \in frontEnds

(* A Job is given to a Worker only while that Worker offers a binary that is
   listed for it (R1.1 criterion 4). *)
AssignedToOfferer ==
  [][\A w \in Peers : (busy'[w] # None /\ busy'[w] # busy[w]) => offers[w] \cap listed[busy'[w]] # {}]_vars

(* A Worker that the operator drained gets no new Job, also after it was
   lost and joined again and after a restart of the Coordinator; only the
   operator ends a drain (R1.7 criterion 3). *)
DrainedGetNothing ==
  [][\A w \in Peers : (ident[w] \in drained /\ busy'[w] # busy[w]) => busy'[w] = None]_vars
DrainLasts == [][\A d \in drained : d \in drained' \/ Register(d)]_vars

(* A Job leaves the queue only for a Worker, or because its Front_End
   cancelled it or is gone: not because a Worker is lost or drained. A step
   that removes one Job and does nothing else is a cancellation here, so that
   NoEligible keeps the Job is checked on traces, where the Job is assigned
   later. *)
QueueKept ==
  [][\A j \in queue : \/ j \in queue'
                      \/ \E w \in workers' : busy'[w] = j
                      \/ owner[j] \notin frontEnds'
                      \/ CancelCall(owner[j], j)]_vars
================================================================================

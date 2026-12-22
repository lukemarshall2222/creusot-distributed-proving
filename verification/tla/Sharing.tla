-------------------------------- MODULE Sharing --------------------------------
(* Lemma traffic of a Session (R3.1, R3.6 criteria 1, 2, 7 and 8, R4.2 criteria
   2 to 4): Workers export Lemmas of their Jobs, the Lemma_Pool stores them and
   forwards them to registered Jobs, and a Worker delivers a Lemma to a Job's
   solver after the Admission_Checker admitted it. Coordinator.tla includes
   this module through INSTANCE under SharingEnabled; ci/tlc checks it on its
   own.

   The state is one record, `sh`, so that the including module has one
   variable for it.

   Jobs. What a Job registration message says of a Job (R3.1 criterion 12) is
   the constant Fact: its Session, Goal_Version, base Task_Hash, Driver and
   Transformation_Pipeline (one number for both hashes), sibling group (0:
   none) and import mark. A Job starts once and ends once.

   Items. A pool item is a Lemma. Source is the Job that exports it, Negated
   says that its Provenance_Record flag is set (R4.2 criterion 3), and Used
   are its used Lemmas. An item belongs to the Session and the Goal_Version
   of its source.

   Admission is abstract: Admissible holds the pairs of an item and a Job for
   which every check of the Admission_Checker passes but used-Lemma order,
   which is modelled (R3.4 criterion 7): the used Lemmas were delivered to
   the Job or exported by it.

   Network. Messages to the Lemma_Pool and forwards to the Workers are sets:
   they arrive in any order. A message is lost, or a forward arrives and
   stays under way (a copy), at the price of a fault; a registration that is
   sent again is the copy of one; `faults` bounds these and the
   restarts of the Lemma_Pool. With Hostile, forwards of any item to any Job
   appear: the Lemma_Pool is not trusted (R3.6 Trust), and what the Workers
   guarantee holds whatever it sends. What such a Lemma_Pool is sent does not
   matter, and is not part of the state then.

   Not modelled: time (the bound <TBD-43> of R3.1 criterion 11 is the
   liveness property Forwarded; the age <TBD-41> of a held Lemma is a step
   that may happen at any time), the order within a pending queue,
   Instantiation_Hints (R4.4), the bytes of an item and its size (R3.6
   criteria 3 to 6), and the Worker's connection to the Lemma_Pool, whose
   loss shows as lost messages and whose return as a registration that is
   sent again. *)
EXTENDS Integers, FiniteSets

CONSTANTS
  \* @type: Set(Int);
  Jobs,
  \* @type: Set(Int);
  Items,
  \* @type: Int -> { s: Int, g: Int, b: Int, d: Int, grp: Int, mark: Bool };
  Fact,
  \* @type: Int -> Int;
  Source,
  \* @type: Set(Int);
  Negated,
  \* @type: Int -> Set(Int);
  Used,
  \* @type: Set(<<Int, Int>>);
  Admissible,
  \* Cross-goal sharing is enabled (R4.2).
  \* @type: Bool;
  CrossGoal,
  \* The most items of a Goal_Version of a Session (TBD-11).
  \* @type: Int;
  MaxItems,
  \* The most Lemmas in a pending queue (TBD-42).
  \* @type: Int;
  MaxPending,
  \* @type: Int;
  MaxFaults,
  \* @type: Bool;
  Hostile

(* @typeAlias: sharing = {
     started: Set(Int), running: Set(Int), exported: Set(Int),
     reg: Set(Int), gone: Set(Int), stored: Set(Int), owed: Set(<<Int, Int>>),
     toPool: Set({ k: Str, n: Int }), toWorker: Set(<<Int, Int>>), sent: Set(<<Int, Int>>),
     admitted: Int -> Set(Int), delivered: Int -> Set(Int), written: Int -> Set(Int),
     pending: Int -> Set(Int), results: Int -> { made: Bool, imports: Set(Int), dep: Bool },
     faults: Int }; *)
Sharing_aliases == TRUE

VARIABLE
  \* @type: $sharing;
  sh

Sessions == {Fact[j].s : j \in Jobs}

(* An equal base Task_Hash fixes the Driver and the Transformation_Pipeline
   (R3.1 criterion 3). *)
ASSUME \A a, b \in Jobs : Fact[a].b = Fact[b].b => Fact[a].d = Fact[b].d

--------------------------------------------------------------------------------
(* The forwarding rule (R3.1 criterion 3, R4.2 criteria 2 to 4). *)
SameGoal(a, b) ==
  /\ a # b /\ Fact[a].s = Fact[b].s /\ Fact[b].mark
  /\ Fact[a].g = Fact[b].g /\ Fact[a].b = Fact[b].b

Sibling(a, b, x) ==
  /\ CrossGoal
  /\ a # b /\ Fact[a].s = Fact[b].s /\ Fact[b].mark
  /\ Fact[a].g # Fact[b].g
  /\ Fact[a].grp # 0 /\ Fact[a].grp = Fact[b].grp /\ Fact[a].d = Fact[b].d
  /\ x \notin Negated

ForwardOk(a, b, x) == SameGoal(a, b) \/ Sibling(a, b, x)

(* The items of the Goal_Version of a Session that the Lemma_Pool stores. *)
StoredOf(j) == {y \in sh.stored : Fact[Source[y]].s = Fact[j].s /\ Fact[Source[y]].g = Fact[j].g}

ExportedBy(j) == {y \in sh.exported : Source[y] = j}

(* The Admission_Checker admits the item for the Job. *)
Admit(x, j) == <<x, j>> \in Admissible /\ Used[x] \subseteq sh.delivered[j] \cup ExportedBy(j)

Fault == sh.faults < MaxFaults

(* The messages to the Lemma_Pool with one more. *)
ToPool(k, n) == IF Hostile THEN sh.toPool ELSE sh.toPool \cup {[k |-> k, n |-> n]}

--------------------------------------------------------------------------------
(* ---- The Workers *)

(* A Job starts, and its Worker registers it (criterion 12). *)
JobStart(j) ==
  /\ j \notin sh.started
  /\ sh' = [sh EXCEPT !.started = @ \cup {j}, !.running = @ \cup {j},
                      !.toPool = ToPool("reg", j)]

(* The connection to the Lemma_Pool is back while the Job runs: it is
   registered again. *)
Reregister(j) ==
  /\ j \in sh.running
  /\ sh' = [sh EXCEPT !.toPool = ToPool("reg", j)]

(* A Job ends (criterion 13). *)
JobEnd(j) ==
  /\ j \in sh.running
  /\ sh' = [sh EXCEPT !.running = @ \ {j}, !.pending[j] = {},
                      !.toPool = ToPool("end", j)]

(* The solver of a running Job exports a Lemma, which passed the export
   filters (criterion 1). *)
Export(x) ==
  /\ Source[x] \in sh.running /\ x \notin sh.exported
  /\ sh' = [sh EXCEPT !.exported = @ \cup {x}, !.toPool = ToPool("item", x)]

(* What a Worker does with a Lemma for a Job (criteria 6 to 8, 14 and 15).
   Admitted, it is recorded as delivered at once (criterion 10). *)
Receive(x, j) ==
  IF j \notin sh.running \/ ~Fact[j].mark THEN sh
  ELSE IF x \in sh.delivered[j] \cup sh.pending[j] \cup ExportedBy(j) THEN sh
  ELSE IF Admit(x, j)
    THEN [sh EXCEPT !.admitted[j] = @ \cup {x}, !.delivered[j] = @ \cup {x}]
  ELSE IF <<x, j>> \in Admissible /\ Cardinality(sh.pending[j]) < MaxPending
    THEN [sh EXCEPT !.pending[j] = @ \cup {x}]
  ELSE sh

WorkerReceives(m) ==
  /\ m \in sh.toWorker
  /\ sh' = [Receive(m[1], m[2]) EXCEPT !.toWorker = @ \ {m}]

(* The same, and the message arrives once more. *)
WorkerReceivesCopy(m) ==
  /\ m \in sh.toWorker /\ Fault
  /\ sh' = [Receive(m[1], m[2]) EXCEPT !.faults = @ + 1]

(* A held Lemma whose used Lemmas have arrived is admitted and delivered
   (criterion 16), unless the Job exported it in the meantime (criterion 8):
   a Lemma_Pool that follows no specification can send a Job a Lemma before
   the Job derives it. *)
Release(y, j) ==
  /\ j \in sh.running /\ y \in sh.pending[j] /\ Admit(y, j)
  /\ y \notin ExportedBy(j)
  /\ sh' = [sh EXCEPT !.pending[j] = @ \ {y}, !.admitted[j] = @ \cup {y}, !.delivered[j] = @ \cup {y}]

(* A held Lemma is given up (criterion 17). *)
Expire(y, j) ==
  /\ y \in sh.pending[j]
  /\ sh' = [sh EXCEPT !.pending[j] = @ \ {y}]

(* The Worker writes a delivered Lemma to the solver. *)
Write(x, j) ==
  /\ j \in sh.running /\ x \in sh.delivered[j] \ sh.written[j]
  /\ sh' = [sh EXCEPT !.written[j] = @ \cup {x}]

(* A Result of the Job, with its import list (criterion 4), as the
   Verdict_Recorder takes it: Lemma-dependent for a Job with the import mark
   (criterion 5) and for one whose Result names an import. The state keeps
   the last Result of each Job. *)
Result(j) ==
  /\ j \in sh.running
  /\ sh' = [sh EXCEPT !.results[j] =
       [made |-> TRUE, imports |-> sh.delivered[j], dep |-> Fact[j].mark \/ sh.delivered[j] # {}]]

--------------------------------------------------------------------------------
(* ---- The Lemma_Pool *)

(* A Job registration message. A Job of a Session that the Lemma_Pool
   deleted is not registered. *)
PoolRegister ==
  \E m \in sh.toPool :
    /\ m.k = "reg"
    /\ sh' = [sh EXCEPT !.toPool = @ \ {m},
                        !.reg = IF Fact[m.n].s \in sh.gone THEN @ ELSE @ \cup {m.n}]

(* A Job-end message. Nothing more is forwarded to the Job. *)
PoolJobEnd ==
  \E m \in sh.toPool :
    /\ m.k = "end"
    /\ sh' = [sh EXCEPT !.toPool = @ \ {m}, !.reg = @ \ {m.n},
                        !.owed = {p \in @ : p[2] # m.n}]

(* A pool item arrives. It is stored when its source is registered and its
   Goal_Version has room (R3.6 criteria 1 and 2), and owed to every
   registered Job that the forwarding rule allows (R3.1 criterion 11);
   otherwise it is discarded. *)
Stores(x) ==
  /\ Source[x] \in sh.reg /\ x \notin sh.stored
  /\ Cardinality(StoredOf(Source[x])) < MaxItems

PoolStore ==
  \E m \in sh.toPool :
    /\ m.k = "item"
    /\ sh' = IF Stores(m.n)
               THEN [sh EXCEPT !.toPool = @ \ {m}, !.stored = @ \cup {m.n},
                               !.owed = @ \cup {<<m.n, b>> : b \in {c \in sh.reg : ForwardOk(Source[m.n], c, m.n)}}]
               ELSE [sh EXCEPT !.toPool = @ \ {m}]

(* The Lemma_Pool sends an item that it owes. *)
PoolForward(x, b) ==
  /\ <<x, b>> \in sh.owed
  /\ sh' = [sh EXCEPT !.owed = @ \ {<<x, b>>}, !.toWorker = @ \cup {<<x, b>>}, !.sent = @ \cup {<<x, b>>}]

(* The Front_End says that a Session is over, or the Coordinator that it was
   dropped; neither is modelled, so the message may come at any time. *)
SessionOver(s) ==
  /\ sh' = [sh EXCEPT !.toPool = ToPool("over", s)]

(* Session-end and Session-drop (R3.6 criterion 7). *)
PoolSessionEnd ==
  \E m \in sh.toPool :
    /\ m.k = "over"
    /\ LET there(j) == Fact[j].s = m.n IN
       sh' = [sh EXCEPT !.toPool = @ \ {m},
                        !.gone = @ \cup {m.n},
                        !.stored = {y \in @ : ~there(Source[y])},
                        !.reg = {j \in @ : ~there(j)},
                        !.owed = {p \in @ : ~there(Source[p[1]]) /\ ~there(p[2])}]

(* A read by identifier changes nothing. *)
PoolRead == UNCHANGED sh

(* The Lemma_Pool starts again with nothing (R3.6 criterion 8). *)
PoolRestart ==
  /\ Fault
  /\ sh' = [sh EXCEPT !.faults = @ + 1, !.reg = {}, !.gone = {}, !.stored = {}, !.owed = {}]

--------------------------------------------------------------------------------
(* ---- Faults *)
Lose ==
  /\ Fault
  /\ \/ \E m \in sh.toPool : sh' = [sh EXCEPT !.faults = @ + 1, !.toPool = @ \ {m}]
     \/ \E m \in sh.toWorker : sh' = [sh EXCEPT !.faults = @ + 1, !.toWorker = @ \ {m}]

(* A Lemma_Pool that follows no specification. *)
Inject(x, j) ==
  /\ Hostile
  /\ sh' = [sh EXCEPT !.toWorker = @ \cup {<<x, j>>}]

InitState ==
  [started |-> {}, running |-> {}, exported |-> {},
   reg |-> {}, gone |-> {}, stored |-> {}, owed |-> {},
   toPool |-> {}, toWorker |-> {}, sent |-> {},
   admitted |-> [j \in Jobs |-> {}], delivered |-> [j \in Jobs |-> {}],
   written |-> [j \in Jobs |-> {}], pending |-> [j \in Jobs |-> {}],
   results |-> [j \in Jobs |-> [made |-> FALSE, imports |-> {}, dep |-> FALSE]], faults |-> 0]

Init == sh = InitState

WorkerNext ==
  \/ \E j \in Jobs : JobStart(j) \/ Reregister(j) \/ JobEnd(j) \/ Result(j)
  \/ \E x \in Items : Export(x)
  \/ \E m \in sh.toWorker : WorkerReceives(m) \/ WorkerReceivesCopy(m)
  \/ \E x \in Items, j \in Jobs : Release(x, j) \/ Expire(x, j) \/ Write(x, j)

PoolNext ==
  \/ PoolRegister \/ PoolJobEnd \/ PoolStore \/ PoolSessionEnd \/ PoolRead \/ PoolRestart
  \/ \E x \in Items, b \in Jobs : PoolForward(x, b)

Next ==
  \/ WorkerNext \/ PoolNext
  \/ \E s \in Sessions : SessionOver(s)
  \/ Lose
  \/ \E x \in Items, j \in Jobs : Inject(x, j)

Spec == Init /\ [][Next]_sh

(* A Lemma_Pool that follows its specification sends what it owes. *)
Live == Spec /\ \A x \in Items, b \in Jobs : WF_sh(PoolForward(x, b))

--------------------------------------------------------------------------------
(* Safety. *)
Pairs == Items \X Jobs

TypeOK ==
  /\ sh.started \subseteq Jobs /\ sh.running \subseteq sh.started /\ sh.exported \subseteq Items
  /\ sh.reg \subseteq Jobs /\ sh.gone \subseteq Sessions /\ sh.stored \subseteq Items
  /\ sh.owed \subseteq Pairs /\ sh.toWorker \subseteq Pairs /\ sh.sent \subseteq Pairs
  /\ sh.toPool \subseteq [k : {"reg", "end", "item", "over"}, n : Jobs \cup Items \cup Sessions]
  /\ \A j \in Jobs :
       /\ sh.admitted[j] \subseteq Items /\ sh.delivered[j] \subseteq Items
       /\ sh.written[j] \subseteq Items /\ sh.pending[j] \subseteq Items
  /\ sh.results \in [Jobs -> [made : BOOLEAN, imports : SUBSET Items, dep : BOOLEAN]]
  /\ sh.faults \in 0..MaxFaults

(* P3.1.2: what the Lemma_Pool forwards between two Jobs of one Goal_Version. *)
SameGoalScope ==
  Hostile \/ \A p \in sh.sent : LET a == Source[p[1]] b == p[2] IN
    Fact[a].g = Fact[b].g =>
      /\ a # b /\ Fact[a].s = Fact[b].s /\ Fact[b].mark
      /\ Fact[a].b = Fact[b].b /\ Fact[a].d = Fact[b].d

(* P4.2.1: and between Jobs of two Goal_Versions. *)
CrossGoalScope ==
  Hostile \/ \A p \in sh.sent : LET a == Source[p[1]] b == p[2] IN
    Fact[a].g # Fact[b].g =>
      /\ Fact[a].s = Fact[b].s /\ Fact[b].mark
      /\ Fact[a].grp = Fact[b].grp /\ Fact[a].d = Fact[b].d
      /\ p[1] \notin Negated

(* P4.2.2. *)
OffMeansSameGoal ==
  Hostile \/ CrossGoal \/ \A p \in sh.sent : Fact[Source[p[1]]].g = Fact[p[2]].g

(* P3.1.5: a delivery follows an admission. With AdmittedOnlyByChecker,
   whatever the Lemma_Pool sends. *)
AdmissionBeforeDelivery == \A j \in Jobs : sh.delivered[j] \subseteq sh.admitted[j]

(* P3.1.8: a Lemma is recorded as delivered before the solver sees it. With
   WrittenAfterRecord. *)
RecordBeforeWrite == \A j \in Jobs : sh.written[j] \subseteq sh.delivered[j]

(* Without an admission nothing is delivered. *)
NothingDelivered == \A j \in Jobs : sh.delivered[j] = {} /\ sh.pending[j] = {}

(* R3.1 criterion 6: no delivery to a Job without the import mark. *)
DeliveryNeedsMark == \A j \in Jobs : sh.delivered[j] # {} => Fact[j].mark

(* P3.1.1: every Result of a Job with the import mark, or with a delivery
   before it, is a Lemma_Dependent_Result. *)
ImportsMakeDependent ==
  \A j \in Jobs : LET r == sh.results[j] IN (r.made /\ (Fact[j].mark \/ r.imports # {})) => r.dep

(* A delivered Lemma has its used Lemmas with the Job (R3.4 criterion 7). *)
UsedOrder ==
  \A j \in Jobs : \A x \in sh.delivered[j] : Used[x] \subseteq sh.delivered[j] \cup ExportedBy(j)

(* P3.1.12, the bound; a held Lemma is not delivered. *)
PendingBound ==
  \A j \in Jobs : Cardinality(sh.pending[j]) <= MaxPending /\ sh.pending[j] \cap sh.delivered[j] = {}

(* P3.6.1, the quota; the Lemma_Pool keeps nothing of a Session that it
   deleted, owes only what it stores, and only to registered Jobs. *)
PoolBound == \A j \in Jobs : Cardinality(StoredOf(j)) <= MaxItems
PoolConsistent ==
  /\ \A y \in sh.stored : Fact[Source[y]].s \notin sh.gone
  /\ \A j \in sh.reg : Fact[j].s \notin sh.gone
  /\ \A p \in sh.owed : p[1] \in sh.stored /\ p[2] \in sh.reg

(* Step properties. *)
AdmittedOnlyByCheckerStep ==
  \A j \in Jobs : \A x \in sh'.admitted[j] \ sh.admitted[j] :
    /\ <<x, j>> \in Admissible /\ Used[x] \subseteq sh.delivered[j] \cup ExportedBy(j)
    /\ j \in sh.running /\ Fact[j].mark
AdmittedOnlyByChecker == [][AdmittedOnlyByCheckerStep]_sh

WrittenAfterRecordStep ==
  \A j \in Jobs : \A x \in sh'.written[j] \ sh.written[j] : x \in sh.delivered[j]
WrittenAfterRecord == [][WrittenAfterRecordStep]_sh

(* R3.1 criterion 8: a Job is not delivered a Lemma that it exported. *)
NoOwnLemmaStep ==
  \A j \in Jobs : \A x \in sh'.delivered[j] \ sh.delivered[j] : x \notin ExportedBy(j)
NoOwnLemma == [][NoOwnLemmaStep]_sh

(* P3.1.4: the import list of a Result names every delivery before it; the
   delivered Lemmas of a Job only grow, and so do its import lists. *)
DeliveredGrowsStep ==
  \A j \in Jobs :
    /\ sh.delivered[j] \subseteq sh'.delivered[j]
    /\ sh'.results[j] # sh.results[j] =>
         sh'.results[j].imports = sh.delivered[j] /\ sh.results[j].imports \subseteq sh'.results[j].imports
DeliveredGrows == [][DeliveredGrowsStep]_sh

(* P3.6.5: a Session-end deletes the items of its Session and no others.
   P3.6.6 (RestartEmpties): after a restart nothing is stored. *)
DeletionStep ==
  (sh'.faults = sh.faults /\ sh'.gone # sh.gone) =>
    \A y \in sh.stored : (y \in sh'.stored) = (Fact[Source[y]].s \notin sh'.gone)
Deletion == [][DeletionStep]_sh

RestartStep == (sh'.faults # sh.faults /\ sh'.stored # sh.stored) => sh'.stored = {} /\ sh'.reg = {} /\ sh'.owed = {}
RestartEmpties == [][RestartStep]_sh

(* P3.1.10: what the Lemma_Pool owes to a Job it sends, unless the Job is not
   registered any more. Time is not modelled: the bound <TBD-43> is a property
   of the runs of tests/sim/forwarding.rs. *)
Forwarded ==
  \A x \in Items, b \in Jobs :
    (<<x, b>> \in sh.owed) ~> (<<x, b>> \in sh.sent \/ b \notin sh.reg)

--------------------------------------------------------------------------------
(* Constants for the configurations next to this file: small test values, not
   proposals for any <TBD-n>. *)
J(s, g, b, d, grp, mark) == [s |-> s, g |-> g, b |-> b, d |-> d, grp |-> grp, mark |-> mark]

(* Jobs 1 and 2 race on one Goal_Version and import; Job 3 is a partition of
   the same Goal_Version without the import mark; item 2 uses item 1. *)
RaceFact == [j \in 1..3 |-> IF j = 3 THEN J(1, 1, 1, 1, 0, FALSE) ELSE J(1, 1, 1, 1, 0, TRUE)]
RaceSource == [x \in 1..2 |-> 1]
RaceUsed == [x \in 1..2 |-> IF x = 2 THEN {1} ELSE {}]
RaceAdmissible == (1..2) \X (1..3)

(* Job 1 of one Goal, Job 2 of a sibling, Job 3 of the same Goal with another
   Driver, Job 4 of another Session: item 1 has the flag of the negated goal,
   item 2 does not. *)
SiblingFact == [j \in 1..4 |->
  CASE j = 1 -> J(1, 1, 1, 1, 7, TRUE)
    [] j = 2 -> J(1, 2, 2, 1, 7, TRUE)
    [] j = 3 -> J(1, 1, 3, 2, 7, TRUE)
    [] OTHER -> J(2, 1, 1, 1, 7, TRUE)]
SiblingSource == [x \in 1..2 |-> 1]
SiblingUsed == [x \in 1..2 |-> {}]
================================================================================

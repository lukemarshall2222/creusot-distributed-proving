--------------------------- MODULE CoordinatorTrace ----------------------------
(* Trace validation (R1.5 criterion 10, Property 10): the traces of one run of
   the Front_End, the Coordinator and the Workers are a behaviour of
   Coordinator.tla.

   validate.py reads the traces and writes the module TraceData, which defines
   the constants of Coordinator.tla for the run, and Events: for each component
   the steps that it took, as actions of the specification, in the order of its
   sequence numbers. `pre` names how many steps of the other components come
   before a step: those before the sending of a message that it received, and
   those with an earlier time. So the traces are merged into a partial order,
   and TLC looks for an order of all steps, within it, that the specification
   allows. NotDone is violated exactly if there is one.

   What a trace does not show. A message that was lost, or that its receiver
   discarded, stays in `net`, where it can stay for ever in the specification
   too. The end of a process leaves no record, so it comes with the first record
   of the next start of the component. A step that repeats what was already
   done (a second welcome, a command that changes nothing) leaves the
   specification's state as it is; each such case says here what must hold. *)
EXTENDS Coordinator, TraceData, Sequences, TLC

VARIABLE pos

Same == UNCHANGED vars

(* Messages under way, by kind. *)
InNet(k) == {m \in net : m.k = k}

(* ---- The Front_End *)
DoPrintFacts(g, n) == race[g].job[n] = "waiting" /\ PrintFacts(g) /\ race'[g].job[n] = "open"

DoJoined(n) ==
  IF BeatMsg(n) \in net THEN ClusterJoined(BeatMsg(n), net \ {BeatMsg(n)}) /\ phase = "running"
                             /\ UNCHANGED <<operator, peers, jobs, workers, environment>>
  ELSE (heardJoin >= n \/ fellBack) /\ Same

DoRevoked(w) ==
  LET ms == {m \in InNet("frevoked") : m.w = w} IN
  IF ms # {} THEN \E m \in ms : FrontEndReceives(m, net \ {m})
  ELSE (\E c \in 1..9 : <<w, c>> \in knownRevoked) /\ Same

DoResult(j, proof) ==
  /\ IsOpenJob(j)
  /\ \E m \in InNet("fresult") :
       /\ m.j = j /\ FrontEndReceives(m, net \ {m})
       /\ proof = (\E v \in verdict'[j[1]] : v.label = "proved")

(* A Result of a Race that has ended: labelled for the record, and nothing else
   (R2.2 criterion 18). *)
DoLateResult(j) == ~IsOpenJob(j) /\ \E m \in InNet("fresult") : m.j = j /\ FrontEndReceives(m, net \ {m})

DoNotRun(j, kinds) ==
  /\ IsOpenJob(j)
  /\ \E m \in net : m.k \in kinds /\ m.j = j /\ FrontEndReceives(m, net \ {m})

(* ---- The Coordinator *)
DoHello(n) ==
  \* The Front_End left the Cluster before its hello was read.
  IF fellBack \/ phase = "finished" THEN session' = session /\ Same
  ELSE FrontEndJoins(n)

DoSubmit(j) == SubmitMsg(j) \in net /\ held[j].st = "none" /\ Submit(SubmitMsg(j))

DoCancel(j) ==
  IF CancelMsg(j) \in net THEN CoordinatorCancel(CancelMsg(j))
  ELSE held[j].st \notin {"queued", "running"} /\ Same

DoForward(w, j) == \E m \in InNet("result") : m.w = w /\ m.j = j /\ Recorded(j, w, m.a) /\ Forward(m)

DoFailed(w, j) == \E m \in InNet("notrun") : m.w = w /\ m.j = j /\ Recorded(j, w, m.a) /\ CoordinatorJobNotRun(m)

DoForwardCancelled(w, j) ==
  LET ms == {m \in InNet("cancelled") : m.w = w /\ m.j = j} IN
  \* A not-running report, which the specification does not put into `net`.
  IF ms # {} THEN \E m \in ms : ForwardCancelled(m) ELSE ~(j \in JobsOf(w)) /\ Same

DoAssign(w, j) ==
  IF j \in JobsOf(w)
    THEN IF runs[w] = [j |-> j, a |-> held[j].tries] \/ ~online[w] THEN Same ELSE AssignAgain(w)
    ELSE CoordinatorAssign(w, j)

DoNoWorker(j) == IF held[j].told THEN Candidates = {} /\ Same ELSE ReportNoWorker(j)

DoOrphan(w) == IF online[w] /\ runs[w] # NoRun /\ ~Recorded(runs[w].j, w, runs[w].a)
                    /\ CancelAtMsg(runs[w].j, w, runs[w].a) \notin net
                 THEN OrphanCancel(w) ELSE Same

(* ---- The Workers *)
DoWorkerAssign(w, j, starts) ==
  LET ms == {m \in InNet("assign") : m.w = w /\ m.j = j /\ [j |-> j, a |-> m.a] \notin seen[w]} IN
  IF ms # {} THEN \E m \in ms : WorkerAssign(m) ELSE ~starts /\ runs[w].j = j /\ Same

DoWorkerCancel(w, j, stops) ==
  LET ms == {m \in InNet("cancelat") : m.w = w /\ m.j = j} IN
  IF stops THEN \E m \in ms : runs[w] = [j |-> j, a |-> m.a] /\ WorkerCancel(m)
  ELSE runs[w].j # j /\ (IF ms # {} THEN \E m \in ms : WorkerCancel(m) ELSE Same)

(* ---- The end of a process or of a connection *)
DoOffline(w) == IF online[w] THEN WorkerDisconnected(w) ELSE Same
DoRunGone(w) == IF runs[w] # NoRun THEN WorkerLocalExit(w, "noproof") ELSE Same
DoWorkerCrash(w) == IF online[w] THEN WorkerCrash(w) ELSE DoRunGone(w)

Do(e) ==
  CASE e.a = "SessionStart"     -> SessionStart
    [] e.a = "GoalAnnounced"    -> GoalAnnounced(e.g)
    [] e.a = "CacheHit"         -> CacheHit(e.g)
    [] e.a = "ProverCall"       -> ProverCall(e.g)
    [] e.a = "FastPassProof"    -> FastPassProof(e.g)
    [] e.a = "Escalate"         -> Escalate(e.g, e.n)
    [] e.a = "PrintFacts"       -> DoPrintFacts(e.g, e.n)
    [] e.a = "FallbackExit"     -> FallbackExit(e.g, e.x)
    [] e.a = "RemoteResult"     -> DoResult(<<e.g, e.n>>, e.x = "proof")
    [] e.a = "LateResult"       -> DoLateResult(<<e.g, e.n>>)
    [] e.a = "NotRun"           -> DoNotRun(<<e.g, e.n>>, {"ffailed", "fcancelled"})
    [] e.a = "NoWorker"         -> DoNotRun(<<e.g, e.n>>, {"fnoworker"})
    [] e.a = "Withdraw"         -> Withdraw(e.g)
    [] e.a = "ClusterJoined"    -> DoJoined(e.n)
    [] e.a = "ClusterLost"      -> ClusterLost
    [] e.a = "Revoked"          -> DoRevoked(e.w)
    [] e.a = "TickGoal"         -> TickGoal(e.g)
    [] e.a = "FinalWrite"       -> FinalWrite
    [] e.a = "Crash"            -> CoordinatorCrash
    [] e.a = "Restart"          -> CoordinatorRestart
    [] e.a = "OldSessionGone"   -> IF session THEN SessionSilent ELSE Same
    [] e.a = "FrontEndJoined"   -> DoHello(e.n)
    [] e.a = "SessionLost"      -> IF session THEN SessionSilent ELSE (fellBack \/ phase = "finished") /\ Same
    [] e.a = "WorkerJoined"     -> WorkerJoined(e.w, e.n)
    [] e.a = "WorkerLost"       -> HeartbeatTimeout(e.w)
    [] e.a = "Submit"           -> DoSubmit(<<e.g, e.n>>)
    [] e.a = "Cancel"           -> DoCancel(<<e.g, e.n>>)
    [] e.a = "Forward"          -> DoForward(e.w, <<e.g, e.n>>)
    [] e.a = "JobNotRun"        -> DoFailed(e.w, <<e.g, e.n>>)
    [] e.a = "ForwardCancelled" -> DoForwardCancelled(e.w, <<e.g, e.n>>)
    [] e.a = "Assign"           -> DoAssign(e.w, <<e.g, e.n>>)
    [] e.a = "ReportNoWorker"   -> DoNoWorker(<<e.g, e.n>>)
    [] e.a = "OrphanCancel"     -> DoOrphan(e.w)
    [] e.a = "Drain"            -> IF e.w \in drained THEN Same ELSE Drain(e.w)
    [] e.a = "Register"         -> IF e.w \in drained THEN Register(e.w) ELSE Same
    [] e.a = "Revoke"           -> IF <<e.w, credential[e.w]>> \in revoked THEN Same ELSE Revoke(e.w)
    [] e.a = "Lists"            -> IF e.w \in registered /\ <<e.w, credential[e.w]>> \notin revoked
                                     THEN Same ELSE RegistryLists(e.w)
    [] e.a = "WorkerAssign"     -> DoWorkerAssign(e.w, <<e.g, e.n>>, e.x = "starts")
    [] e.a = "WorkerCancel"     -> DoWorkerCancel(e.w, <<e.g, e.n>>, e.x = "stops")
    [] e.a = "WorkerExit"       -> runs[e.w].j = <<e.g, e.n>> /\ WorkerLocalExit(e.w, e.x)
    [] e.a = "WorkerNotRun"     -> runs[e.w].j = <<e.g, e.n>> /\ WorkerJobNotRun(e.w)
    [] e.a = "Offline"          -> DoOffline(e.w)
    [] e.a = "RunGone"          -> DoRunGone(e.w)
    [] e.a = "WorkerCrash"      -> DoWorkerCrash(e.w)

Ready(c) == /\ pos[c] < Len(Events[c])
            /\ \A p \in Events[c][pos[c] + 1].pre : pos[p[1]] >= p[2]

TraceInit == Init /\ pos = [c \in Components |-> 0] /\ TLCSet(1, 0)

TraceNext == \E c \in Components :
  /\ Ready(c)
  /\ Do(Events[c][pos[c] + 1])
  /\ pos' = [pos EXCEPT ![c] = @ + 1]

TraceSpec == TraceInit /\ [][TraceNext]_<<vars, pos>>

NotDone == \E c \in Components : pos[c] < Len(Events[c])

RECURSIVE Steps(_)
Steps(cs) == IF cs = {} THEN 0 ELSE LET c == CHOOSE x \in cs : TRUE IN pos[c] + Steps(cs \ {c})

(* Says how far the search came, for the report of a trace that is no
   behaviour. *)
Progress == LET n == Steps(Components) IN
  IF n > TLCGet(1) THEN TLCSet(1, n) /\ PrintT(<<"progress", n, pos>>) ELSE TRUE
================================================================================

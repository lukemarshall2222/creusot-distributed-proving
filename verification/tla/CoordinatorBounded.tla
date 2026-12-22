--------------------------- MODULE CoordinatorBounded --------------------------
(* Bounded model checking of Coordinator.tla with Apalache
   (sched/apalache-nightly): more Goals, Workers, faults and commands than TLC
   can enumerate, but only a few steps: `length` in
   CoordinatorBounded.apalache.json. From Init these would end before a Job is
   assigned, so the check starts from Connected, a reachable state in which the
   interesting steps are next. The safety properties alone: liveness is checked
   by TLC.

   Small test bounds, not a proposal for <TBD-4> or any other <TBD-n>. *)
EXTENDS Coordinator

ConstInit ==
  /\ Goals = {"g1_OF_GOAL", "g2_OF_GOAL", "g3_OF_GOAL"}
  /\ Workers = {"w1_OF_WORKER", "w2_OF_WORKER", "w3_OF_WORKER"}
  /\ NoGoal = "none_OF_GOAL"
  /\ NoWorker = "nobody_OF_WORKER"
  /\ Registered = {"w1_OF_WORKER", "w2_OF_WORKER"}
  /\ Offers = {1, 2, Unlisted, Uncalibrated}
  /\ ClusterOn \in BOOLEAN
  /\ Fallback \in {"local", "unresolved"}
  /\ Retries = 2
  /\ Deadline = 3
  /\ MaxIncarnation = 2
  /\ Members = 2
  /\ RaceSizes = {1, 2}
  /\ MaxJobs = 4
  /\ MaxOpen = 2
  /\ RaceDeadline = 2
  /\ ProofDeadline = 1
  /\ CertDeadline = 1
  /\ Answers = {"proof", "uncertified", "invalid", "noproof"}
  /\ StopOnInvalid \in BOOLEAN
  /\ MaxFaults = 4
  /\ MaxCommands = 3
  /\ Hostile = FALSE
  /\ SharingEnabled = FALSE

(* The Front_End and the registered Workers are connected, with any offers, and
   every Goal was escalated, with a Race that can be submitted: two members for
   each but the first. *)
Connected ==
  /\ ClusterOn
  /\ phase = "running"
  /\ stage = [g \in Goals |-> "escalated"]
  /\ verdict = [g \in Goals |-> {}]
  /\ solving = [g \in Goals |-> FALSE]
  /\ age = [g \in Goals |-> 0]
  /\ race = [g \in Goals |-> [NoRace EXCEPT !.st = "going", !.job = [n \in Numbers |->
       IF n = 1 \/ (n = 2 /\ g # "g1_OF_GOAL") THEN "waiting" ELSE "none"]]]
  /\ heardJoin = 1 /\ fellBack = FALSE /\ knownRevoked = {}
  /\ up = TRUE /\ inc = 1 /\ session = TRUE /\ joins = 1
  /\ registered = Registered
  /\ credential = [w \in Workers |-> 1]
  /\ revoked = {} /\ drained = {} /\ timedOut = {}
  /\ connected = Registered /\ eligible = Registered
  /\ offer \in [Workers -> Offers \cup {NotOffered}]
  /\ \A w \in Workers : (offer[w] = NotOffered) = (w \notin Registered)
  /\ held = [j \in JobIds |-> [st |-> "none", w |-> NoWorker, tries |-> 0, told |-> FALSE]]
  /\ online = [w \in Workers |-> w \in Registered]
  /\ runs = [w \in Workers |-> NoRun]
  /\ seen = [w \in Workers |-> {}]
  /\ net = {} /\ faults = 0 /\ commands = 0
  /\ submitted = {}
  /\ localProof = [g \in Goals |-> "none"]
  /\ assigned = [j \in JobIds |-> 0]
  /\ sharing = Sh!InitState

Invariants ==
  /\ TypeOK /\ AtMostOneVerdict /\ NoLostGoals /\ NonRaceProofRecorded
  /\ NoEscalationAfterLocalProof /\ CacheHitStaysLocal /\ FastPassBeforeSubmission
  /\ EligibleIsDefined /\ AttemptBound /\ BoundedVerdict /\ OneJobPerWorker
  /\ FallbackCovers /\ OffMeansLocal
  /\ OpenJobBound /\ RaceComposition /\ WonIsProved /\ LostAwaitsNothing
  /\ RaceDeadlineEnds /\ FallbackEndsRaces
  /\ CertifiedHasStoredEntry /\ CertificationInTime /\ RaceBound

StepInvariants ==
  /\ VerdictStableStep /\ AssignmentsAllowedStep /\ UnassignableStaysQueuedStep
  /\ LossFailsJobsStep /\ DrainKeepsJobsStep /\ RefusedRecordsNothingStep
  /\ RevokedNeverDecidesStep /\ CancelIsolatedStep /\ CancelledForwardedStep
  /\ SilentSessionDroppedStep /\ CopyChangesNothingStep /\ FallbackFinalStep
  /\ ReplacedAfterRestartStep /\ UncheckedNeverWinsStep /\ RaceDeadlineCancelsStep
  /\ LateChangesNothingStep /\ ProofWinsStep /\ StopPolicyStep
================================================================================

/-
The reference definitions of the decision functions, and the trace model
of a Session.

`classify`, `mostInformative`, `label`, `labelFromChecker`, `acceptRemote`
and `validate` are the functions of the same names in
`crates/dp-core/src/{labels,verdict,cache_key}.rs`, over the facts that
those functions read. They are executable:
`DP/Ref/Main.lean` runs them, and `tests/diff/label_lean_vs_rust/`
compares the Rust functions with them on every input.
-/
import DP.Model

namespace DP

inductive Answer where
  | valid | invalid | timeout | outOfMemory | stepLimitExceeded | unknown | failure | highFailure
  deriving DecidableEq, Repr

/-- A non-proof outcome, most informative first (R7.2). -/
inductive Outcome where
  | standaloneInvalid | checkedIncomplete | unchecked | dependentInvalid
  | timeout | unknown | failed | unresolved
  deriving DecidableEq, Repr

/-- The place of an outcome in the information order. -/
def Outcome.rank : Outcome → Nat
  | .standaloneInvalid => 0 | .checkedIncomplete => 1 | .unchecked => 2 | .dependentInvalid => 3
  | .timeout => 4 | .unknown => 5 | .failed => 6 | .unresolved => 7

/-- The more informative of two outcomes; the first where they are equal. -/
def better (best o : Outcome) : Outcome := if o.rank < best.rank then o else best

/-- `most_informative`: the least outcome of the list in the information
order, and unresolved when there is none (R7.2 criterion 5). -/
def mostInformative (os : List Outcome) : Outcome := os.foldl better .unresolved

inductive Label where
  | provedStandalone | certified | nonProof (o : Outcome)
  deriving DecidableEq, Repr

/-- The label says that the Goal is proved. -/
def Label.isProof : Label → Bool
  | .provedStandalone | .certified => true
  | .nonProof _ => false

/-- What `label` reads of a Result and of the Front_End's knowledge of
its Job. -/
structure ResultFacts where
  answer : Answer
  /-- The Result's Task_Hash is that of the local print. -/
  taskHashMatches : Bool
  /-- The Transformation_Pipeline yields exactly one task. -/
  oneTask : Bool
  partition : Bool
  importMark : Bool
  /-- The Result lists no imports. -/
  importsEmpty : Bool
  /-- Its import-set hash is the hash of the empty set. -/
  importsHashEmpty : Bool
  /-- The Lock_File lists its solver binary as an Unpatched_Solver for its
  prover and version. -/
  unpatched : Bool
  /-- The local solver binary differed from the Lock_File. -/
  binaryMismatch : Bool
  certifyAll : Bool

def bound (f : ResultFacts) : Bool := f.taskHashMatches && f.oneTask

def lemmaDependent (f : ResultFacts) : Bool :=
  f.importMark || !f.importsEmpty || !f.importsHashEmpty || !f.unpatched || f.binaryMismatch

/-- Every condition of R7.1 criterion 2. -/
def standalone (f : ResultFacts) : Bool :=
  !f.certifyAll && f.answer == Answer.valid && bound f && !f.partition && !lemmaDependent f

def classify (a : Answer) (dependent : Bool) : Option Outcome :=
  match a with
  | .valid => none
  | .invalid => some (if dependent then .dependentInvalid else .standaloneInvalid)
  | .timeout => some .timeout
  | .outOfMemory | .stepLimitExceeded | .unknown => some .unknown
  | .failure | .highFailure => some .failed

def label (f : ResultFacts) : Label :=
  match classify f.answer (lemmaDependent f) with
  | some o => .nonProof o
  | none => if standalone f then .provedStandalone else .nonProof .unchecked

/-- What the shell established about a Result from the Cluster. -/
structure RemoteFacts where
  signatureValid : Bool
  registered : Bool
  revoked : Bool
  submitted : Bool
  limitsConsistent : Bool
  importsConsistent : Bool

def authentic (r : RemoteFacts) : Bool :=
  r.signatureValid && r.registered && !r.revoked && r.submitted && r.limitsConsistent && r.importsConsistent

/-- `accept_remote`: accepted exactly when authentic and bound. -/
def acceptRemote (f : ResultFacts) (r : RemoteFacts) : Bool := authentic r && bound f

/-- What the shell established about a certificate. -/
structure CheckFacts where
  produced : Bool
  checkerPinned : Bool
  signaturePinned : Bool
  boundToLocalPrint : Bool
  accepted : Bool
  complete : Bool
  stored : Bool
  /-- The outcome and the end of the storage came by the certification
  deadline. -/
  inTime : Bool
  /-- The binding checks that the checker run does not itself make (R5.3
  criteria 13, 9, 19 and 15): the option list is that of the TCB_Document,
  every assumption is an Assertion of the local print as the Front_End
  reads it, the certificate is in the supported fragment, and it is no
  Alethe proof with a hole. -/
  optionsListed : Bool
  assumptionsAsserted : Bool
  inFragment : Bool
  noHole : Bool

def bindings (c : CheckFacts) : Bool :=
  c.optionsListed && c.assumptionsAsserted && c.inFragment && c.noHole

def certifies (c : CheckFacts) : Bool :=
  c.produced && c.checkerPinned && c.signaturePinned && c.boundToLocalPrint && c.accepted && c.complete && c.stored
    && c.inTime && bindings c

/-- `label_from_checker_output` (R5.3): an accepted, bound and stored
certificate by the deadline, certified when it is complete; anything else is
unchecked. -/
def labelFromChecker (c : CheckFacts) : Label :=
  let checked := c.produced && c.checkerPinned && c.signaturePinned && c.boundToLocalPrint && c.accepted && c.stored
    && bindings c
  if !checked || !c.inTime then .nonProof .unchecked
  else if c.complete then .certified
  else .nonProof .checkedIncomplete

/-- P5.3.1: certified exactly when every fact holds. -/
theorem labelFromChecker_certified (c : CheckFacts) :
    labelFromChecker c = .certified ↔ certifies c = true := by
  cases c with
  | mk a b d e f g h i j k l m =>
    cases a <;> cases b <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> cases i <;>
      cases j <;> cases k <;> cases l <;> cases m <;> decide

/-- What `validate_entry` establishes about a Result_Cache entry before it
is labelled (R7.5 criterion 9). -/
structure CacheFacts where
  /-- The Lock_File lists the entry's solver binary for its prover and
  version. -/
  listed : Bool
  /-- The local limit is the reference limit scaled by the entry's
  Calibration value. -/
  limitConsistent : Bool
  /-- The import-set hash is the hash of the stored import list. -/
  importsConsistent : Bool

/-- The result of `validate_entry`: valid, or the first check that failed. -/
inductive Validation where
  | valid | binaryMismatch | limitMismatch | importsMismatch
  deriving DecidableEq, Repr

/-- `validate_entry`. -/
def validate (c : CacheFacts) : Validation :=
  if !c.listed then .binaryMismatch
  else if !c.limitConsistent then .limitMismatch
  else if !c.importsConsistent then .importsMismatch
  else .valid

def validEntry (c : CacheFacts) : Bool := c.listed && c.limitConsistent && c.importsConsistent

/-- An entry is valid exactly when `validate` says so. -/
theorem validEntry_iff (c : CacheFacts) : validEntry c = true ↔ validate c = .valid := by
  cases c with
  | mk a b d => cases a <;> cases b <;> cases d <;> simp [validEntry, validate]

/-! ### The trace model

A Session is a sequence of events that reach the Verdict_Recorder:
Results, checker runs, Result_Cache hits and the ends of Races. The state
is the Verdicts and, for each Goal, the outcomes of the Jobs that did not
prove it.
-/

/-- What a Session knows by itself: its Goals, how it prints them, its
Lock_File and its settings. -/
structure Session (W : World) where
  Goal : Type
  decGoal : DecidableEq Goal
  /-- The Front_End's own print of the Goal. -/
  printLocal : Goal → W.Problem
  /-- The Transformation_Pipeline yields one task for the Goal. -/
  oneTask : Goal → Bool
  /-- Task_Hashes can be compared. -/
  hashEq : W.Hash → W.Hash → Bool
  hashEq_iff : ∀ a b, hashEq a b = true ↔ a = b
  /-- The Lock_File marks the solver as an Unpatched_Solver. -/
  unpatched : W.Solver → Bool
  certifyAll : Bool
  /-- A standalone Invalid answer ends the Race of its Goal (R2.2
  criterion 16). -/
  stopOnInvalid : Bool

/-- A Result as it reaches the Verdict_Recorder: what it claims, and for a
Result from the Cluster what the shell established about it. -/
structure ResultEvent (W : World) where
  answer : Answer
  taskHash : W.Hash
  /-- The solver that the Result names: prover, version, binary hash. -/
  solver : W.Solver
  partition : Bool
  importMark : Bool
  importsEmpty : Bool
  importsHashEmpty : Bool
  binaryMismatch : Bool
  /-- `none` for a run that the Front_End started on this machine. -/
  remote : Option RemoteFacts

/-- A run of the checker on a certificate. -/
structure CheckEvent (W : World) where
  cert : W.Cert
  /-- The Task_Hash of the reference file that the checker was given. -/
  referenceHash : W.Hash
  produced : Bool
  checkerPinned : Bool
  signaturePinned : Bool
  /-- What the checker that ran printed: accept or not. -/
  accepted : Bool
  complete : Bool
  stored : Bool
  inTime : Bool
  optionsListed : Bool
  assumptionsAsserted : Bool
  inFragment : Bool
  noHole : Bool

/-- A Result_Cache hit: the stored Result, of a local run or of a Worker,
and what its validation established. -/
structure CacheEvent (W : World) where
  result : ResultEvent W
  validation : CacheFacts

inductive Event (W : World) (S : Session W) where
  | result (g : S.Goal) (r : ResultEvent W)
  | check (g : S.Goal) (c : CheckEvent W)
  | cacheHit (g : S.Goal) (c : CacheEvent W)
  /-- The Race of the Goal ends: every Job of it has answered or is given
  up. It may come more than once, and before or after other events of the
  Goal. -/
  | raceEnd (g : S.Goal)

variable {W : World} {S : Session W}

/-- The facts that the Front_End computes for a Result of Goal `g`. -/
def resultFacts (S : Session W) (g : S.Goal) (r : ResultEvent W) : ResultFacts where
  answer := r.answer
  taskHashMatches := S.hashEq r.taskHash (W.hash (S.printLocal g))
  oneTask := S.oneTask g
  partition := r.partition
  importMark := r.importMark
  importsEmpty := r.importsEmpty
  importsHashEmpty := r.importsHashEmpty
  unpatched := S.unpatched r.solver
  binaryMismatch := r.binaryMismatch
  certifyAll := S.certifyAll

/-- `accept_result` for a local run, `accept_remote` for a Result from the
Cluster. -/
def accepted (S : Session W) (g : S.Goal) (r : ResultEvent W) : Bool :=
  match r.remote with
  | none => bound (resultFacts S g r)
  | some f => acceptRemote (resultFacts S g r) f

/-- The facts of a checker run for Goal `g`: the reference is bound to
the local print when its hash is that of the print and the print is one
task. -/
def checkFacts (S : Session W) (g : S.Goal) (c : CheckEvent W) : CheckFacts where
  produced := c.produced
  checkerPinned := c.checkerPinned
  signaturePinned := c.signaturePinned
  boundToLocalPrint := S.hashEq c.referenceHash (W.hash (S.printLocal g)) && S.oneTask g
  accepted := c.accepted
  complete := c.complete
  stored := c.stored
  inTime := c.inTime
  optionsListed := c.optionsListed
  assumptionsAsserted := c.assumptionsAsserted
  inFragment := c.inFragment
  noHole := c.noHole

/-- The proof label that a Result gives its Goal, if any (`decide`). -/
def resultLabel (S : Session W) (g : S.Goal) (r : ResultEvent W) : Option Label :=
  if accepted S g r && label (resultFacts S g r) == Label.provedStandalone then
    some .provedStandalone else none

/-- The outcome of an accepted Result that does not prove its Goal. A
Result that is not accepted has none: it is discarded. -/
def resultOutcome (S : Session W) (g : S.Goal) (r : ResultEvent W) : Option Outcome :=
  if accepted S g r then
    match label (resultFacts S g r) with
    | .nonProof o => some o
    | _ => none
  else none

/-- The proof label that a checker run gives its Goal, if any
(`label_from_checker_output`). -/
def checkLabel (S : Session W) (g : S.Goal) (c : CheckEvent W) : Option Label :=
  if labelFromChecker (checkFacts S g c) == Label.certified then some .certified else none

/-- The outcome of a checker run that does not certify. -/
def checkOutcome (S : Session W) (g : S.Goal) (c : CheckEvent W) : Option Outcome :=
  match labelFromChecker (checkFacts S g c) with
  | .nonProof o => some o
  | _ => none

/-- The Verdicts of a Session: at most one per Goal. -/
def Verdicts (S : Session W) := S.Goal → Option Label

/-- `record_verdict`: the first Verdict of a Goal stays. -/
def record (S : Session W) (v : Verdicts S) (g : S.Goal) (l : Label) : Verdicts S :=
  fun g' => match v g' with
    | some old => some old
    | none => if S.decGoal g' g |>.decide then some l else none

/-- The state of the Verdict_Recorder. -/
structure State (S : Session W) where
  verdicts : Verdicts S
  /-- The outcomes of the Jobs of a Goal that did not prove it. -/
  lost : S.Goal → List Outcome

def recordIn (S : Session W) (st : State S) (g : S.Goal) (l : Label) : State S :=
  { st with verdicts := record S st.verdicts g l }

/-- A Job of the Goal lost its Race with this outcome. -/
def lose (S : Session W) (st : State S) (g : S.Goal) (o : Outcome) : State S :=
  { st with lost := fun g' => if S.decGoal g' g |>.decide then o :: st.lost g' else st.lost g' }

/-- `end_lost_race`: a Race without a winner gives the most informative
outcome of its Jobs. -/
def endRace (S : Session W) (st : State S) (g : S.Goal) : State S :=
  recordIn S st g (.nonProof (mostInformative (st.lost g)))

/-- A Result arrives. One that proves is recorded; one that is accepted
and does not prove is an outcome of its Race, which a standalone Invalid
answer ends where the Session is set so; one that is not accepted is
discarded. A late Result changes no Verdict, since the first one stays. -/
def stepResult (S : Session W) (st : State S) (g : S.Goal) (r : ResultEvent W) : State S :=
  match resultLabel S g r with
  | some l => recordIn S st g l
  | none =>
    match resultOutcome S g r with
    | some o =>
      if S.stopOnInvalid && o == Outcome.standaloneInvalid then endRace S (lose S st g o) g
      else lose S st g o
    | none => st

def stepCheck (S : Session W) (st : State S) (g : S.Goal) (c : CheckEvent W) : State S :=
  match checkLabel S g c with
  | some l => recordIn S st g l
  | none =>
    match checkOutcome S g c with
    | some o => lose S st g o
    | none => st

/-- One event. A Result_Cache entry that passes its validation is
labelled as a Result received in the current Session (R7.1 criterion 6);
one that does not is a miss. -/
def step (S : Session W) (st : State S) : Event W S → State S
  | .result g r => stepResult S st g r
  | .check g c => stepCheck S st g c
  | .cacheHit g c => if validEntry c.validation then stepResult S st g c.result else st
  | .raceEnd g => endRace S st g

/-- The Result that an event hands to the Verdict_Recorder, if any. -/
def delivers : Event W S → Option (S.Goal × ResultEvent W)
  | .result g r => some (g, r)
  | .cacheHit g c => if validEntry c.validation then some (g, c.result) else none
  | _ => none

/-- The state after a trace, from nothing. -/
def run (S : Session W) (trace : List (Event W S)) : State S :=
  trace.foldl (step S) { verdicts := fun _ => none, lost := fun _ => [] }

/-- The Verdict of a Goal at the end of a Session (`final_label`): its
recorded Verdict, and otherwise the most informative outcome of its Jobs,
which is unresolved when there is none. -/
def finalLabel (S : Session W) (st : State S) (g : S.Goal) : Label :=
  match st.verdicts g with
  | some l => l
  | none => .nonProof (mostInformative (st.lost g))

end DP

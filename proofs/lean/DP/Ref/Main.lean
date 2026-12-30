/-
`dp-lean-ref`: the executable reference definitions (R7.1 criterion 5).

Reads requests from standard input and prints one answer for each. A
request and an answer are canonical S-expressions (design decision D-7,
`docs/formats/canonical-sexp.abnf`): an atom is `<decimal length>:<bytes>`
and a list is `(` items `)`. Each request is on a line of its own, and so
is each answer. A request is a list: the name of a definition, then its
arguments as atoms. A fact is the atom `0` or `1`.

  (label A f1 … f9)          A: an answer name; facts in the order of
                             `ResultFacts`
  (checker f1 … f12)         facts in the order of `CheckFacts`
  (accept f1 … f8)           the six `RemoteFacts`, then `taskHashMatches`
                             and `oneTask`
  (classify A d)
  (most-informative o1 … on) outcome names, any number
  (validate f1 f2 f3)        facts in the order of `CacheFacts`
  (compose-plan T P I E L A D now deadline)
                             the arguments of `compose_plan` (P5.2.8), with
                             lists as lists: T a skeleton
                             `(parsed format (commands) (open))`, a command
                             `(kind pinned closed nested)`; P Lemma proofs
                             `(lemma negation skeleton)`; I the import
                             list; E elements
                             `(id kind text (deps) (used) (names))`; L and A
                             assertions `(name text)`; D the declared names
  (canon driver pipeline path task (items…) (partitions…))
                             the reference `canon` (P4.1.16): the hashes,
                             the goal path and the base Task_Hash in
                             hexadecimal as atoms; an item `(c command)` or
                             `(m comment)`, a command and a
                             Partition_Assumption with a token as an atom
                             and a list as a list

  (admit L T A E V)          the arguments of the reference `admit`
                             (P3.4.3), numbers for hashes, names and
                             identifiers: L a Lemma
                             `(id size reading record hashed signature)`,
                             a reading `((symbols) q b a f w s)` with a
                             symbol `(name theory)`, a record
                             `(path hash job base (partitions) logic
                             config driver pipeline binary worker (deps)
                             (used) goal flag)`, a name `(kind number)`
                             with the letter of the kind, and `()` for a
                             reading or a record that is not there; T a
                             target `(path hash driver pipeline logic
                             failed (vocabulary) (items) partitioning
                             (partitions) limit)`; A the admitted
                             sequence; E the exports; V the registry view
                             `((registered) (revoked))`
The answer is an atom: a label name of `proof.json`, `accept` or
`discard`, an outcome name of the TCB_Document or `proof`, the name of a
validation result, the text of a plan or of the reason for which there is
none, the names of a Printed_Goal as a text of several lines or `failure`
for a canonicalization failure, `admitted` or `rejected` with the reason
category for an admission, or `error` for a request that is not one
of these.
-/
import DP.Trace
import DP.Admission
import DP.Ref.ComposePlan
import DP.Ref.Canon

open DP
open DP.Ref

/-! ### Canonical S-expressions -/

inductive Sexp where
  | atom (s : String)
  | list (items : List Sexp)
  deriving Inhabited

/-- A decimal length without leading zeros, up to the colon. -/
def readLength : List UInt8 → Nat → Bool → Option (Nat × List UInt8)
  | [], _, _ => none
  | b :: rest, n, any =>
    if b = 58 then (if any then some (n, rest) else none)
    else if 48 ≤ b ∧ b ≤ 57 then
      -- No digit follows a leading zero.
      if any ∧ n = 0 then none else readLength rest (n * 10 + (b.toNat - 48)) true
    else none

mutual
/-- One expression and the bytes after it. Atoms are of ASCII bytes here:
the names of this file have no others. -/
partial def parseSexp : List UInt8 → Option (Sexp × List UInt8)
  | [] => none
  | 40 :: rest => (parseItems rest []).map fun (items, rest) => (.list items, rest)
  | bytes =>
    match readLength bytes 0 false with
    | none => none
    | some (n, rest) =>
      if rest.length < n ∨ (rest.take n).any (· ≥ 128) then none
      else some (.atom (String.ofList ((rest.take n).map fun b => Char.ofNat b.toNat)), rest.drop n)
partial def parseItems : List UInt8 → List Sexp → Option (List Sexp × List UInt8)
  | [], _ => none
  | 41 :: rest, acc => some (acc.reverse, rest)
  | bytes, acc =>
    match parseSexp bytes with
    | none => none
    | some (item, rest) => parseItems rest (item :: acc)
end

/-- The whole input is one expression. -/
def parseWhole (bytes : List UInt8) : Option Sexp :=
  match parseSexp bytes with
  | some (e, []) => some e
  | _ => none

def printAtom (s : String) : String := s!"{s.utf8ByteSize}:{s}"

/-! ### Names -/

def answerOf : String → Option Answer
  | "valid" => some .valid | "invalid" => some .invalid | "timeout" => some .timeout
  | "out-of-memory" => some .outOfMemory | "step-limit-exceeded" => some .stepLimitExceeded
  | "unknown" => some .unknown | "failure" => some .failure | "high-failure" => some .highFailure
  | _ => none

def outcomeName : Outcome → String
  | .standaloneInvalid => "standalone-invalid" | .checkedIncomplete => "checked-incomplete"
  | .unchecked => "unchecked" | .dependentInvalid => "dependent-invalid" | .timeout => "timeout"
  | .unknown => "unknown" | .failed => "failed" | .unresolved => "unresolved"

def outcomeOf : String → Option Outcome
  | "standalone-invalid" => some .standaloneInvalid | "checked-incomplete" => some .checkedIncomplete
  | "unchecked" => some .unchecked | "dependent-invalid" => some .dependentInvalid
  | "timeout" => some .timeout | "unknown" => some .unknown | "failed" => some .failed
  | "unresolved" => some .unresolved
  | _ => none

def labelName : Label → String
  | .provedStandalone => "proved-standalone" | .certified => "certified" | .nonProof o => outcomeName o

def validationName : Validation → String
  | .valid => "valid" | .binaryMismatch => "binary-mismatch" | .limitMismatch => "limit-mismatch"
  | .importsMismatch => "imports-mismatch"

def bit : String → Option Bool
  | "0" => some false | "1" => some true | _ => none

/-! ### Requests -/

def atoms (items : List Sexp) : Option (List String) :=
  items.mapM fun | .atom s => some s | .list _ => none

def answerWords : List String → String
  | ["label", a, f1, f2, f3, f4, f5, f6, f7, f8, f9] =>
    match answerOf a, [f1, f2, f3, f4, f5, f6, f7, f8, f9].mapM bit with
    | some a, some [b1, b2, b3, b4, b5, b6, b7, b8, b9] =>
      labelName (label { answer := a, taskHashMatches := b1, oneTask := b2, partition := b3,
                         importMark := b4, importsEmpty := b5, importsHashEmpty := b6,
                         unpatched := b7, binaryMismatch := b8, certifyAll := b9 })
    | _, _ => "error"
  | ["checker", f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11] =>
    match [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11].mapM bit with
    | some [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11] =>
      labelName (labelFromChecker { produced := b1, checkerPinned := b2, signaturePinned := b3,
                                    boundToLocalPrint := b4, accepted := b5, complete := b6, stored := b7,
                                    inTime := b8, optionsListed := b9, assumptionsAsserted := b10,
                                    inFragment := b11 })
    | _ => "error"
  | ["accept", f1, f2, f3, f4, f5, f6, f7, f8] =>
    match [f1, f2, f3, f4, f5, f6, f7, f8].mapM bit with
    | some [b1, b2, b3, b4, b5, b6, b7, b8] =>
      let facts : ResultFacts := { answer := .valid, taskHashMatches := b7, oneTask := b8, partition := false,
                                   importMark := false, importsEmpty := true, importsHashEmpty := true,
                                   unpatched := true, binaryMismatch := false, certifyAll := false }
      if acceptRemote facts { signatureValid := b1, registered := b2, revoked := b3, submitted := b4,
                              limitsConsistent := b5, importsConsistent := b6 } then "accept" else "discard"
    | _ => "error"
  | ["classify", a, d] =>
    match answerOf a, bit d with
    | some a, some d => match classify a d with | some o => outcomeName o | none => "proof"
    | _, _ => "error"
  | "most-informative" :: os =>
    match os.mapM outcomeOf with
    | some os => outcomeName (mostInformative os)
    | none => "error"
  | ["validate", f1, f2, f3] =>
    match [f1, f2, f3].mapM bit with
    | some [b1, b2, b3] =>
      validationName (validate { listed := b1, limitConsistent := b2, importsConsistent := b3 })
    | _ => "error"
  | _ => "error"

/-! ### The request of `compose_plan` -/

def numbers : Sexp → Option (List Nat)
  | .list items => items.mapM fun | .atom s => s.toNat? | .list _ => none
  | .atom _ => none

def commandOf : Sexp → Option Cmd
  | .list [.atom k, .atom p, .atom c, .atom n] => do
    let kind ← match k with
      | "assume" => some CmdKind.assume | "step" => some CmdKind.step
      | "assume-push" => some CmdKind.assumePush | "step-pop" => some CmdKind.stepPop
      | "other" => some CmdKind.other
      | _ => none
    pure { kind := kind, pinned := (← bit p), closed := (← bit c), nested := (← bit n) }
  | _ => none

def skeletonOf : Sexp → Option Skeleton
  | .list [.atom p, .atom f, .list commands, opens] => do
    let format ← match f with
      | "cpc" => some PFormat.cpc | _ => none
    pure { parsed := (← bit p), format := format, commands := (← commands.mapM commandOf),
           opens := (← numbers opens) }
  | _ => none

def lemmaProofOf : Sexp → Option LemmaProof
  | .list [.atom l, .atom n, skeleton] => do
    pure { lemma := (← l.toNat?), negation := (← n.toNat?), proof := (← skeletonOf skeleton) }
  | _ => none

def elementOf : Sexp → Option Element
  | .list [.atom id, .atom k, .atom text, deps, used, names] => do
    let kind ← match k with
      | "lemma" => some EKind.lemma | "hint" => some EKind.hint | _ => none
    pure { id := (← id.toNat?), kind := kind, text := (← text.toNat?), deps := (← numbers deps),
           used := (← numbers used), names := (← numbers names) }
  | _ => none

def assertionOf : Sexp → Option Assertion
  | .list [.atom name, .atom text] => do pure { name := (← name.toNat?), text := (← text.toNat?) }
  | _ => none

def listOf {α : Type} (f : Sexp → Option α) : Sexp → Option (List α)
  | .list items => items.mapM f
  | .atom _ => none

def composeAnswer : List Sexp → String
  | [target, proofs, imports, pool, loc, assumed, declared, .atom now, .atom deadline] =>
    let plan := do
      pure (composePlan (← skeletonOf target) (← listOf lemmaProofOf proofs) (← numbers imports)
        (← listOf elementOf pool) (← listOf assertionOf loc) (← listOf assertionOf assumed)
        (← numbers declared) (← now.toNat?) (← deadline.toNat?))
    match plan with
    | some plan => planText plan
    | none => "error"
  | _ => "error"

/-! ### The request of `canon` -/

partial def termOf : Sexp → DP.Ref.Canon.T
  | .atom a => .atom a
  | .list items => .list (items.map termOf)

def itemOf : Sexp → Option DP.Ref.Canon.Item
  | .list [.atom "c", command] => some (.command (termOf command))
  | .list [.atom "m", .atom text] => some (.comment text)
  | _ => none

def canonAnswer : List Sexp → String
  | [.atom driver, .atom pipeline, .atom path, .atom task, .list items, .list partitions] =>
    match items.mapM itemOf with
    | some items =>
      match DP.Ref.Canon.canonText driver pipeline path task items (partitions.map termOf) with
      | .ok text => text
      | .error _ => "failure"
    | none => "error"
  | _ => "error"

/-! ### The request of `admit` -/

def nameOf : Sexp → Option Admission.Name
  | .list [.atom k, .atom id] => do
    let kind ← match k with
      | "s" => some Admission.NameKind.srt | "f" => some Admission.NameKind.fn
      | "h" => some Admission.NameKind.hyp | "g" => some Admission.NameKind.goal
      | "p" => some Admission.NameKind.part
      | _ => none
    pure { kind := kind, id := (← id.toNat?) }
  | _ => none

def symbolOf : Sexp → Option Admission.Symbol
  | .list [.atom name, .atom theory] => do pure { name := (← name.toNat?), theory := (← bit theory) }
  | _ => none

/-- A reading, or none for the empty list. -/
def readingOf : Sexp → Option (Option Admission.Reading)
  | .list [] => some none
  | .list [symbols, .atom q, .atom b, .atom a, .atom f, .atom w, .atom s] => do
    pure (some { symbols := (← listOf symbolOf symbols), quantifier := (← bit q), binder := (← bit b),
                 annotation := (← bit a), freeVariable := (← bit f), wellSorted := (← bit w),
                 boolean := (← bit s) })
  | _ => none

/-- A record, or none for the empty list. -/
def provOf : Sexp → Option (Option Admission.Prov)
  | .list [] => some none
  | .list [.atom path, .atom hash, .atom job, .atom base, partitions, .atom logic, .atom config,
           .atom driver, .atom pipeline, .atom binary, .atom worker, deps, used, goal, .atom flag] => do
    pure (some { goalPath := (← path.toNat?), goalHash := (← hash.toNat?), job := (← job.toNat?),
                 baseTaskHash := (← base.toNat?), partitions := (← listOf nameOf partitions),
                 logic := (← logic.toNat?), config := (← config.toNat?), driver := (← driver.toNat?),
                 pipeline := (← pipeline.toNat?), binary := (← binary.toNat?),
                 worker := (← worker.toNat?), deps := (← listOf nameOf deps), used := (← numbers used),
                 negGoal := (← nameOf goal), negGoalInDeps := (← bit flag) })
  | _ => none

def lemmaOf : Sexp → Option Admission.Lemma
  | .list [.atom id, .atom size, reading, prov, .atom hashed, .atom signature] => do
    pure { id := (← id.toNat?), size := (← size.toNat?), reading := (← readingOf reading),
           prov := (← provOf prov), hashed := (← hashed.toNat?), signatureValid := (← bit signature) }
  | _ => none

def targetOf : Sexp → Option Admission.Target
  | .list [.atom path, .atom hash, .atom driver, .atom pipeline, .atom logic, .atom failed, vocabulary,
           items, .atom partitioning, partitions, .atom limit] => do
    pure { goalPath := (← path.toNat?), goalHash := (← hash.toNat?), driver := (← driver.toNat?),
           pipeline := (← pipeline.toNat?), logic := (← logic.toNat?), canonFailed := (← bit failed),
           vocabulary := (← numbers vocabulary), items := (← listOf nameOf items),
           partitioning := (← bit partitioning), partitions := (← listOf nameOf partitions),
           limit := (← limit.toNat?) }
  | _ => none

def viewOf : Sexp → Option Admission.View
  | .list [registered, revoked] => do
    pure { registered := (← numbers registered), revoked := (← numbers revoked) }
  | _ => none

def reasonName : Admission.Reason → String
  | .malformed => "malformed" | .authentication => "authentication" | .hygiene => "hygiene"
  | .pipelineMismatch => "pipeline-mismatch" | .partition => "partition"
  | .missingDependency => "missing-dependency" | .usedLemmaOrder => "used-lemma-order"

def admitAnswer : List Sexp → String
  | [l, t, admitted, exports, v] =>
    let decision := do
      pure (Admission.admit (← lemmaOf l) (← targetOf t) (← numbers admitted) (← numbers exports)
        (← viewOf v))
    match decision with
    | some .admitted => "admitted"
    | some (.rejected r) => s!"rejected {reasonName r}"
    | none => "error"
  | _ => "error"

def answer (line : String) : String :=
  match parseWhole line.toUTF8.toList with
  | some (.list (.atom "canon" :: arguments)) => canonAnswer arguments
  | some (.list (.atom "compose-plan" :: arguments)) => composeAnswer arguments
  | some (.list (.atom "admit" :: arguments)) => admitAnswer arguments
  | some (.list items) => match atoms items with
    | some words => answerWords words
    | none => "error"
  | _ => "error"

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  stdout.putStrLn (printAtom (answer ((line.splitOn "\n").headD "")))
  -- A caller may wait for the answer before it sends the next request.
  stdout.flush
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)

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
  (checker f1 … f8)          facts in the order of `CheckFacts`
  (accept f1 … f8)           the six `RemoteFacts`, then `taskHashMatches`
                             and `oneTask`
  (classify A d)
  (most-informative o1 … on) outcome names, any number
  (validate f1 f2 f3)        facts in the order of `CacheFacts`

The answer is an atom: a label name of `proof.json`, `accept` or
`discard`, an outcome name of the TCB_Document or `proof`, the name of a
validation result, or `error` for a request that is not one of these.
-/
import DP.Trace

open DP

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
  | ["checker", f1, f2, f3, f4, f5, f6, f7, f8] =>
    match [f1, f2, f3, f4, f5, f6, f7, f8].mapM bit with
    | some [b1, b2, b3, b4, b5, b6, b7, b8] =>
      labelName (labelFromChecker { produced := b1, checkerPinned := b2, signaturePinned := b3,
                                    boundToLocalPrint := b4, accepted := b5, complete := b6, stored := b7,
                                    inTime := b8 })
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

def answer (line : String) : String :=
  match parseWhole line.toUTF8.toList with
  | some (.list items) => match atoms items with
    | some words => answerWords words
    | none => "error"
  | _ => "error"

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  stdout.putStrLn (printAtom (answer ((line.splitOn "\n").headD "")))
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)

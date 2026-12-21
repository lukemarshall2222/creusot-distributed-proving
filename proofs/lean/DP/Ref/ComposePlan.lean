/-
The executable reference definition of `compose_plan` (R5.2, P5.2.8).

It states the composition plan of design C12, steps 1 to 6 and 8, over
lists. The Rust function `dp_core::compose_plan::compose_plan` is tested
against it on generated inputs (`tests/diff/compose_lean_vs_rust/`): the
plan, or the reason for which there is none, is the same.

Formulas, Canonical_Names and identifiers are numbers, one for each
distinct text; two formulas match exactly when their numbers are equal.
-/

namespace DP.Ref

inductive PFormat where
  | cpc | alethe
  deriving DecidableEq

inductive CmdKind where
  | assume | step | assumePush | stepPop | anchor | other
  deriving DecidableEq

/-- A command of a received proof: what it is, and whether the rule that
it names is pinned. -/
structure Cmd where
  kind : CmdKind
  pinned : Bool

/-- The supported fragment of a format (R5.2). -/
def allowedCmd : PFormat → Cmd → Bool
  | .cpc, c =>
    match c.kind with
    | .assume | .assumePush => true
    | .step | .stepPop => c.pinned
    | .anchor | .other => false
  | .alethe, c =>
    match c.kind with
    | .assume | .anchor => true
    | .step => c.pinned
    | .assumePush | .stepPop | .other => false

/-- A received proof, as far as the plan reads it. -/
structure Skeleton where
  parsed : Bool
  format : PFormat
  commands : List Cmd
  opens : List Nat

structure LemmaProof where
  lemma : Nat
  negation : Nat
  proof : Skeleton

inductive EKind where
  | lemma | hint
  deriving DecidableEq

/-- A Lemma or an Instantiation_Hint that the Front_End resolved. -/
structure Element where
  id : Nat
  kind : EKind
  text : Nat
  deps : List Nat
  used : List Nat
  names : List Nat

structure Assertion where
  name : Nat
  text : Nat

inductive Abort where
  | malformedProof | bannedCommand | formatMismatch
  | missingImport (id : Nat)
  | targetMismatch | unmappedSymbol | dependencyCycle
  | missingProof (id : Nat)
  | lemmaMismatch | provenanceMismatch | compositionTimeout

inductive Source where
  | loc | assumed
  | earlier (id : Nat)
  | negation

structure PStep where
  id : Nat
  kind : EKind
  proof : Nat
  sources : List Source

structure Plan where
  format : PFormat
  steps : List PStep
  target : List Source

/-! ### The obligation (R5.1) -/

/-- The element that an identifier stands for: the first with it. -/
def resolve (pool : List Element) (id : Nat) : Option Element :=
  pool.find? fun e => e.id == id

/-- `seen`, and at its end those of `more` that it lacks. -/
def withAll (seen more : List Nat) : List Nat :=
  more.foldl (fun s x => if s.contains x then s else s ++ [x]) seen

/-- Visits the members in the order in which they are found. The fuel is
more than the members there can be. -/
def closureLoop (pool : List Element) : Nat → List Nat → Nat → Except Nat (List Nat)
  | 0, seen, _ => .ok seen
  | fuel + 1, seen, k =>
    match seen[k]? with
    | none => .ok seen
    | some id =>
      match resolve pool id with
      | none => .error id
      | some e => closureLoop pool fuel (if e.kind == .lemma then withAll seen e.used else seen) (k + 1)

/-- The closure of `roots` under the used-Lemma edges, whose sources are
Lemmas, or the first identifier of it that the pool lacks. -/
def closure (roots : List Nat) (pool : List Element) : Except Nat (List Nat) :=
  closureLoop pool (roots.length + pool.foldl (fun n e => n + e.used.length) 0 + 1) (withAll [] roots) 0

/-- The imports whose text the target proof assumes. -/
def matching (imports : List Nat) (pool : List Element) (opens : List Nat) : List Nat :=
  imports.filter fun id =>
    match resolve pool id with
    | some e => opens.contains e.text
    | none => false

/-! ### Step 1: the received proofs -/

def receivedOne (s : Skeleton) (format : PFormat) : Option Abort :=
  if !s.parsed then some .malformedProof
  else if !(s.commands.all (allowedCmd s.format)) then some .bannedCommand
  else if s.format != format then some .formatMismatch
  else none

def received (target : Skeleton) (proofs : List LemmaProof) : Option Abort :=
  match receivedOne target target.format with
  | some a => some a
  | none => proofs.findSome? fun p => receivedOne p.proof target.format

/-! ### Step 2: the target proof -/

def isAsserted (s : List Assertion) (x : Nat) : Bool :=
  s.any fun a => a.text == x

def isNamed (s : List Assertion) (names : List Nat) (x : Nat) : Bool :=
  s.any fun a => a.text == x && names.contains a.name

/-- The first of `ids` whose text is `x`. -/
def withText (ids : List Nat) (pool : List Element) (x : Nat) : Option Nat :=
  ids.find? fun id =>
    match resolve pool id with
    | some e => e.text == x
    | none => false

def targetSources (opens : List Nat) (loc assumed : List Assertion) (imports : List Nat)
    (pool : List Element) : Option (List Source) :=
  opens.mapM fun f =>
    if isAsserted loc f then some Source.loc
    else if isAsserted assumed f then some Source.assumed
    else (withText imports pool f).map Source.earlier

/-! ### Step 3: the names -/

def subset (a b : List Nat) : Bool :=
  a.all fun x => b.contains x

def allMapped (ids : List Nat) (pool : List Element) (declared : List Nat) : Bool :=
  ids.all fun id =>
    match resolve pool id with
    | some e => subset e.names declared && subset e.deps declared
    | none => true

/-! ### Step 4: the order -/

def isReady (pool : List Element) (placed : List Nat) (x : Nat) : Bool :=
  match resolve pool x with
  | none => false
  | some e => e.kind == .hint || subset e.used placed

/-- The place of `x` in the import list, or the length of the list. -/
def position : List Nat → Nat → Nat → Nat
  | [], _, k => k
  | y :: ys, x, k => if y == x then k else position ys x (k + 1)

/-- Of the members that are ready, the first in the import list, and then
the one with the least identifier. -/
def pick (todo placed imports : List Nat) (pool : List Element) : Option Nat :=
  let step (best : Option (Nat × Nat)) (x : Nat) : Option (Nat × Nat) :=
    if isReady pool placed x then
      let pos := position imports x 0
      match best with
      | none => some (pos, x)
      | some (rank, b) => if pos < rank || (pos == rank && x < b) then some (pos, x) else best
    else best
  (todo.foldl step none).map fun p => p.2

def arrangeLoop (imports : List Nat) (pool : List Element) : Nat → List Nat → List Nat → Option (List Nat)
  | 0, todo, order => if todo.isEmpty then some order else none
  | fuel + 1, todo, order =>
    if todo.isEmpty then some order
    else
      match pick todo order imports pool with
      | none => none
      | some x => arrangeLoop imports pool fuel (todo.filter fun y => y != x) (order ++ [x])

/-- The order of the justifications; `none` when the used-Lemma graph has
a cycle. -/
def arrange (ob imports : List Nat) (pool : List Element) : Option (List Nat) :=
  arrangeLoop imports pool (ob.length + 1) ob []

/-! ### Steps 5 and 6: the justifications -/

def lemmaSources (opens : List Nat) (negation : Nat) (loc assumed : List Assertion)
    (pool : List Element) (e : Element) (known : List Nat) : Except Abort (List Source) :=
  opens.mapM fun f =>
    if isNamed loc e.deps f then .ok Source.loc
    else if isNamed assumed e.deps f then .ok Source.assumed
    else
      match withText e.used pool f with
      | some id => .ok (Source.earlier id)
      | none =>
        if f == negation then .ok Source.negation
        else if isAsserted loc f || isAsserted assumed f then .error Abort.provenanceMismatch
        else
          match withText known pool f with
          | some _ => .error Abort.provenanceMismatch
          | none => .error Abort.lemmaMismatch

def justify (order : List Nat) (pool : List Element) (proofs : List LemmaProof)
    (loc assumed : List Assertion) : Except Abort (List PStep) :=
  order.mapM fun id =>
    match resolve pool id with
    | none => .error (Abort.missingImport id)
    | some e =>
      match e.kind with
      | .hint => .ok { id := id, kind := .hint, proof := 0, sources := [] }
      | .lemma =>
        match proofs.findIdx? fun p => p.lemma == id with
        | none => .error (Abort.missingProof id)
        | some p =>
          match proofs[p]? with
          | none => .error (Abort.missingProof id)
          | some lp =>
            match lemmaSources lp.proof.opens lp.negation loc assumed pool e order with
            | .error a => .error a
            | .ok sources => .ok { id := id, kind := .lemma, proof := p, sources := sources }

/-! ### The plan -/

/-- The composition plan, or the first fault in the order of the steps. -/
def composePlan (target : Skeleton) (proofs : List LemmaProof) (imports : List Nat)
    (pool : List Element) (loc assumed : List Assertion) (declared : List Nat)
    (now deadline : Nat) : Except Abort Plan :=
  match received target proofs with
  | some a => .error a
  | none =>
    match closure imports pool with
    | .error id => .error (Abort.missingImport id)
    | .ok _ =>
      match targetSources target.opens loc assumed imports pool with
      | none => .error Abort.targetMismatch
      | some sources =>
        match closure (matching imports pool target.opens) pool with
        | .error id => .error (Abort.missingImport id)
        | .ok ob =>
          if !allMapped ob pool declared then .error Abort.unmappedSymbol
          else
            match arrange ob imports pool with
            | none => .error Abort.dependencyCycle
            | some order =>
              match justify order pool proofs loc assumed with
              | .error a => .error a
              | .ok steps =>
                if now >= deadline then .error Abort.compositionTimeout
                else .ok { format := target.format, steps := steps, target := sources }

/-! ### The answer as a text -/

def abortName : Abort → String
  | .malformedProof => "malformed-proof" | .bannedCommand => "banned-command"
  | .formatMismatch => "format-mismatch" | .missingImport id => s!"missing-import {id}"
  | .targetMismatch => "target-mismatch" | .unmappedSymbol => "unmapped-symbol"
  | .dependencyCycle => "dependency-cycle" | .missingProof id => s!"missing-proof {id}"
  | .lemmaMismatch => "lemma-mismatch" | .provenanceMismatch => "provenance-mismatch"
  | .compositionTimeout => "composition-timeout"

def sourceName : Source → String
  | .loc => "l" | .assumed => "a" | .earlier id => s!"e{id}" | .negation => "n"

def sourcesText (s : List Source) : String :=
  ",".intercalate (s.map sourceName)

def stepText (s : PStep) : String :=
  let kind := match s.kind with | .lemma => "L" | .hint => "H"
  s!"{s.id}:{kind}:{s.proof}:{sourcesText s.sources}"

def planText : Except Abort Plan → String
  | .error a => "abort " ++ abortName a
  | .ok p =>
    let format := match p.format with | .cpc => "cpc" | .alethe => "alethe"
    s!"plan {format} [{";".intercalate (p.steps.map stepText)}] [{sourcesText p.target}]"

end DP.Ref

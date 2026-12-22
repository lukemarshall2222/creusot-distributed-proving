/-
The executable reference `canon` (R4.1, P4.1.16): the Canonical_Names
and canonical formulas of a Printed_Goal, read as its commands and the
comments between them.

It reads the commands to the declarations of `DP/Canon.lean`, with
every reference to a `:named` label replaced by the labelled term, the
labels and the attributes other than patterns removed, and the bound
vars named by their binders; finds the components of the reference
graph; and names the declared symbols with `DP.Canon.assign`, of which
`assign_injective` is proved. The hash is SHA-256, as a name of the
Canonical_Name grammar.

The size limits of `crates/dp-canon` are not part of the reference.
-/
import Std.Data.HashMap
import DP.Canon

namespace DP.Ref.Canon

open DP.Canon

/-! ### SHA-256 and the names -/

def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

def sha256 (message : ByteArray) : ByteArray := Id.run do
  -- The message, a one bit, zeros, and the length in bits.
  let bits : UInt64 := message.size.toUInt64 * 8
  let mut data := message.push 0x80
  while data.size % 64 != 56 do
    data := data.push 0
  for i in [0:8] do
    data := data.push (bits >>> (56 - 8 * i).toUInt64).toUInt8
  let mut h : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  for block in [0:data.size / 64] do
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [0:16] do
      let off := block * 64 + i * 4
      w := w.set! i ((data[off]!.toUInt32 <<< 24) ||| (data[off + 1]!.toUInt32 <<< 16) ||| (data[off + 2]!.toUInt32 <<< 8) ||| data[off + 3]!.toUInt32)
    for i in [16:64] do
      let x := w[i - 15]!
      let y := w[i - 2]!
      let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
      let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h[0]!
    let mut b := h[1]!
    let mut c := h[2]!
    let mut d := h[3]!
    let mut e := h[4]!
    let mut f := h[5]!
    let mut g := h[6]!
    let mut hh := h[7]!
    for i in [0:64] do
      let s1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let t1 := hh + s1 + ch + sha256K[i]! + w[i]!
      let s0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t2 := s0 + maj
      hh := g
      g := f
      f := e
      e := d + t1
      d := c
      c := b
      b := a
      a := t1 + t2
    h := #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]
  let mut out := ByteArray.empty
  for word in h do
    for i in [0:4] do
      out := out.push (word >>> (24 - 8 * i).toUInt32).toUInt8
  return out

def base32Alphabet : Array Char := "abcdefghijklmnopqrstuvwxyz234567".toList.toArray

/-- The 52 characters of a digest in base 32 (RFC 4648, lower case, no
padding). -/
def base32 (digest : ByteArray) : String := Id.run do
  let mut out := ""
  let mut bits : Nat := 0
  let mut have_ : Nat := 0
  for byte in digest.toList do
    bits := (bits <<< 8 ||| byte.toNat) &&& 0xffff
    have_ := have_ + 8
    while have_ ≥ 5 do
      have_ := have_ - 5
      out := out.push base32Alphabet[(bits >>> have_) &&& 31]!
  if have_ > 0 then
    out := out.push base32Alphabet[(bits <<< (5 - have_)) &&& 31]!
  return out

def Kind.letter : Kind → String
  | .sort => "s" | .function => "f" | .hypothesis => "h" | .goal => "g" | .partition => "p"

/-- The text of a description or a canonical formula. -/
partial def printD : DTree → String
  | .name n => n
  | .idx k => s!"#{k}"
  | .tok s => s
  | .nil => "()"
  | .cons a b => "(" ++ printD a ++ rest b ++ ")"
where
  rest : DTree → String
    | .nil => ""
    | .cons a b => " " ++ printD a ++ rest b
    | other => " . " ++ printD other

def sexpAtom (s : String) : String := s!"{s.utf8ByteSize}:{s}"

def sexpList (atoms : List String) : String := "(" ++ String.join (atoms.map sexpAtom) ++ ")"

/-- The text that is hashed: the tag and the parts as one canonical
S-expression. -/
def preText : Pre → String
  | .sym driver pipeline members index =>
    let text := "(" ++ " ".intercalate (members.map fun (k, n, d) => s!"({Kind.letter k} {n} {printD d})") ++ ")"
    sexpList ["dp/canon/sym/v1", driver, pipeline, text, toString index]
  | .hyp driver pipeline formula => sexpList ["dp/canon/hyp/v1", driver, pipeline, printD formula]
  | .goal driver pipeline path task formula => sexpList ["dp/canon/goal/v1", driver, pipeline, path, task, printD formula]
  | .part driver pipeline formula => sexpList ["dp/canon/part/v1", driver, pipeline, printD formula]

def preKind : Pre → Kind
  | .sym _ _ members index => (members.getD index (.sort, "", .nil)).1
  | .hyp .. => .hypothesis
  | .goal .. => .goal
  | .part .. => .partition

/-- The hash function of the names. -/
def nameOf (pre : Pre) : String :=
  s!"dp_{Kind.letter (preKind pre)}_{base32 (sha256 (preText pre).toUTF8)}"

/-! ### Reading the commands -/

/-- A term, a sort or a command as the script grammar reads it. -/
inductive T where
  | atom (s : String)
  | list (items : List T)
  deriving Inhabited

def mk (items : List Tree) : Tree := items.foldr .cons .nil

structure St where
  decls : Array Decl := #[]
  functions : Std.HashMap String Nat := {}
  sorts : Std.HashMap String Nat := {}
  labels : Std.HashMap String Tree := {}

abbrev M := StateT St (Except String)

structure Env where
  /-- The bound vars with their names in a canonical formula, the
  innermost first. -/
  terms : List (String × String) := []
  sorts : List (String × String) := []
  depth : Nat := 0

def bound (list : List (String × String)) (name : String) : Option String :=
  (list.find? fun p => p.1 == name).map (·.2)

def reserved : List String := [
  "!", "_", "as", "BINARY", "DECIMAL", "exists", "HEXADECIMAL", "forall", "lambda", "let", "match", "NUMERAL",
  "par", "STRING", "assert", "check-sat", "check-sat-assuming", "declare-const", "declare-datatype",
  "declare-datatypes", "declare-fun", "declare-sort", "define-fun", "define-fun-rec", "define-funs-rec",
  "define-sort", "echo", "exit", "get-assertions", "get-assignment", "get-info", "get-model", "get-option",
  "get-proof", "get-unsat-assumptions", "get-unsat-core", "get-value", "pop", "push", "reset",
  "reset-assertions", "set-info", "set-logic", "set-option"]

def first (s : String) : Char := s.toList.headD ' '

def isKeyword (s : String) : Bool := first s == ':'

def isNumeral (s : String) : Bool := !s.isEmpty && s.toList.all Char.isDigit

/-- A symbol, plain or quoted: no literal and no keyword. -/
def isSymbol (s : String) : Bool :=
  let c := first s
  !s.isEmpty && !(c.isDigit || c == '"' || c == ':' || c == '#')

def symbolOf : T → M String
  | .atom a => if isSymbol a then pure a else throw "no symbol"
  | .list _ => throw "no symbol"

def itemsOf : T → M (List T)
  | .list items => pure items
  | .atom _ => throw "no list"

def headOf : List T → Option String
  | .atom h :: _ => some h
  | _ => none

partial def verbatim : T → Tree
  | .atom a => .tok a
  | .list items => mk (items.map verbatim)

def declare (name : String) (kind : Kind) : M Nat := do
  let st ← get
  if reserved.contains name then throw "a reserved word is declared"
  if kind == .function && st.labels.contains name then throw "a label and a declared symbol"
  let index := st.decls.size
  if kind == .sort then
    if st.sorts.contains name then throw "declared twice"
    set { st with sorts := st.sorts.insert name index, decls := st.decls.push ⟨name, kind, .nil⟩ }
  else
    if st.functions.contains name then throw "declared twice"
    set { st with functions := st.functions.insert name index, decls := st.decls.push ⟨name, kind, .nil⟩ }
  pure index

def describe (index : Nat) (body : Tree) : M Unit :=
  modify fun st => { st with decls := st.decls.modify index fun d => { d with body := body } }

partial def sortOf (t : T) (env : Env) : M Tree := do
  match t with
  | .atom a =>
    match bound env.sorts a with
    | some b => pure (.tok b)
    | none =>
      match (← get).sorts[a]? with
      | some index => pure (.sym index)
      | none => pure (.tok a)
  | .list items =>
    if headOf items == some "_" then pure (verbatim t)
    else return mk (← items.mapM fun item => sortOf item env)

/-- The vars of a binder list `((x S) …)`, the latest first, and
the list in a canonical formula. -/
def binders (list : T) (env : Env) : M (List (String × String) × Tree) := do
  let mut found := []
  let mut out := #[]
  let mut index := 0
  for binder in ← itemsOf list do
    match binder with
    | .list [var, srt] =>
      let name := s!"v{env.depth}_{index}"
      out := out.push (mk [.tok name, ← sortOf srt env])
      found := (← symbolOf var, name) :: found
      index := index + 1
    | _ => throw "no sorted var"
  pure (found, mk out.toList)

def under (env : Env) (found : List (String × String)) : Env :=
  { env with terms := found ++ env.terms, depth := env.depth + 1 }

mutual
partial def termOf (t : T) (env : Env) : M Tree := do
  match t with
  | .atom a =>
    match bound env.terms a with
    | some b => pure (.tok b)
    | none =>
      let st ← get
      match st.labels[a]? with
      | some labelled => pure labelled
      | none =>
        match st.functions[a]? with
        | some index => pure (.sym index)
        | none => pure (.tok a)
  | .list items =>
    let head := (headOf items).getD ""
    let n := items.length
    let second := items.getD 1 default
    let third := items.getD 2 default
    if (head == "forall" || head == "exists" || head == "lambda") && n == 3 then
      let (found, list) ← binders second env
      return mk [.tok head, list, ← termOf third (under env found)]
    else if head == "let" && n == 3 then
      let mut found := []
      let mut out := #[]
      let mut index := 0
      for binding in ← itemsOf second do
        match binding with
        | .list [var, value] =>
          let name := s!"v{env.depth}_{index}"
          out := out.push (mk [.tok name, ← termOf value env])
          found := (← symbolOf var, name) :: found
          index := index + 1
        | _ => throw "no binding"
      return mk [.tok "let", mk out.toList, ← termOf third (under env found)]
    else if head == "match" && n == 3 then
      let scrutinee ← termOf second env
      let mut cases := #[]
      for arm in ← itemsOf third do
        match arm with
        | .list [pattern, body] =>
          let mut found := []
          let shown ← match pattern with
            | .atom a =>
              -- A symbol alone is a ctor without arguments if one
              -- is declared, else a var.
              let name ← symbolOf pattern
              match (← get).functions[name]?, bound env.terms a with
              | some index, none => pure (Tree.sym index)
              | _, _ =>
                found := [(a, s!"v{env.depth}_0")]
                pure (Tree.tok s!"v{env.depth}_0")
            | .list [] => throw "a pattern without a constructor"
            | .list (ctor :: vars) =>
              let name ← symbolOf ctor
              let made := match (← get).functions[name]? with
                | some index => Tree.sym index
                | none => Tree.tok name
              let mut out := #[made]
              let mut index := 0
              for var in vars do
                let given := s!"v{env.depth}_{index}"
                found := (← symbolOf var, given) :: found
                out := out.push (.tok given)
                index := index + 1
              pure (mk out.toList)
          cases := cases.push (mk [shown, ← termOf body (under env found)])
        | _ => throw "no case of a match"
      return mk [.tok "match", scrutinee, mk cases.toList]
    else if head == "!" && n ≥ 2 then annotated items env
    else if head == "as" && n == 3 then
      return mk [.tok "as", ← termOf second env, ← sortOf third env]
    else if head == "_" && n == 3 && (match second with | .atom "is" => true | _ => false) then
      return mk [.tok "_", .tok "is", ← termOf third env]
    else if head == "_" then pure (verbatim t)
    else if ["forall", "exists", "lambda", "let", "match", "!", "as"].contains head then throw "no term"
    else return mk (← items.mapM fun item => termOf item env)

/-- `(! t attributes…)`: the patterns stay, every other attribute goes,
and a `:named` label is remembered for the references to it. -/
partial def annotated (items : List T) (env : Env) : M Tree := do
  let body ← termOf (items.getD 1 default) env
  let mut kept := #[]
  let mut label : Option String := none
  let mut rest := items.drop 2
  while !rest.isEmpty do
    let key ← match rest.head! with
      | .atom a => if isKeyword a then pure a else throw "no attribute"
      | .list _ => throw "no attribute"
    let value : Option T := match rest.tail with
      | .atom a :: _ => if isKeyword a then none else some (.atom a)
      | v :: _ => some v
      | [] => none
    rest := rest.drop (if value.isSome then 2 else 1)
    match key, value with
    | ":named", some name =>
      let name ← symbolOf name
      let st ← get
      if env.depth > 0 then throw "a label under a binder"
      if st.functions.contains name || st.labels.contains name || label.isSome then throw "a label defined twice"
      if reserved.contains name then throw "a reserved word is a label"
      label := some name
    | ":named", none => throw "a label without a name"
    | ":pattern", some terms =>
      let terms ← (← itemsOf terms).mapM fun tm => termOf tm env
      kept := (kept.push (.tok ":pattern")).push (mk terms)
    | ":no-pattern", some tm => kept := (kept.push (.tok ":no-pattern")).push (← termOf tm env)
    | ":pattern", none => throw "a pattern attribute without a value"
    | ":no-pattern", none => throw "a pattern attribute without a value"
    | _, _ => pure ()
  if let some name := label then
    modify fun st => { st with labels := st.labels.insert name body }
  if kept.isEmpty then pure body else pure (mk (.tok "!" :: body :: kept.toList))
end

/-- The parameters and the result sort of a definition, and its body
under the parameters. -/
def definition (parameters result body : T) : M (Tree × Tree × Tree) := do
  let env : Env := {}
  let (found, list) ← binders parameters env
  let result ← sortOf result env
  let body ← termOf body (under env found)
  pure (list, result, body)

/-- One datatype declaration, `(par (A…) (ctors…))` or
`(ctors…)`, of the sort `index` with `arity` parameters. -/
def datatype (index arity : Nat) (declaration : T) : M Unit := do
  let parts ← itemsOf declaration
  let (parameters, ctors) ← match parts with
    | [.atom "par", parameters, ctors] => pure (← itemsOf parameters, ← itemsOf ctors)
    | _ => pure ([], parts)
  if parameters.length != arity then throw "another number of parameters"
  let mut sorts := []
  let mut names := #[]
  let mut k := 0
  for parameter in parameters do
    sorts := (← symbolOf parameter, s!"v0_{k}") :: sorts
    names := names.push (Tree.tok s!"v0_{k}")
    k := k + 1
  let env : Env := { sorts := sorts }
  let shown := mk names.toList
  let mut out := #[]
  for ctor in ctors do
    match ← itemsOf ctor with
    | [] => throw "a constructor without a name"
    | name :: selectors =>
      let made ← declare (← symbolOf name) .function
      let mut fields := #[Tree.sym made]
      for selector in selectors do
        match selector with
        | .list [name, srt] =>
          let field ← declare (← symbolOf name) .function
          let srt ← sortOf srt env
          describe field (mk [.tok "selector", .sym index])
          fields := fields.push (mk [.sym field, srt])
        | _ => throw "no selector"
      describe made (mk [.tok "constructor", .sym index])
      out := out.push (mk fields.toList)
  describe index (mk [.tok "datatype", shown, mk out.toList])

/-- One command: the Assertion, if it is one. -/
def command (t : T) (logic : Option String) : M (Option Tree × Option String) := do
  let items ← itemsOf t
  let some head := headOf items | throw "a command without a name"
  match head, items.drop 1 with
  | "set-logic", [name] =>
    if logic.isSome then throw "the logic is set twice"
    pure (none, some (← symbolOf name))
  | "declare-sort", [name, arity] =>
    let .atom arity := arity | throw "no arity"
    if !isNumeral arity then throw "no arity"
    let index ← declare (← symbolOf name) .sort
    describe index (mk [.tok "declare-sort", .tok arity])
    pure (none, logic)
  | "define-sort", [name, parameters, body] =>
    let mut sorts := []
    let mut names := #[]
    let mut k := 0
    for parameter in ← itemsOf parameters do
      sorts := (← symbolOf parameter, s!"v0_{k}") :: sorts
      names := names.push (Tree.tok s!"v0_{k}")
      k := k + 1
    let body ← sortOf body { sorts := sorts }
    let index ← declare (← symbolOf name) .sort
    describe index (mk [.tok "define-sort", mk names.toList, body])
    pure (none, logic)
  | "declare-fun", [name, arguments, result] =>
    let env : Env := {}
    let arguments := mk (← (← itemsOf arguments).mapM fun s => sortOf s env)
    let result ← sortOf result env
    let index ← declare (← symbolOf name) .function
    describe index (mk [.tok "declare-fun", arguments, result])
    pure (none, logic)
  | "declare-const", [name, result] =>
    let result ← sortOf result {}
    let index ← declare (← symbolOf name) .function
    -- A constant is a function without arguments.
    describe index (mk [.tok "declare-fun", .nil, result])
    pure (none, logic)
  | "define-fun", [name, parameters, result, body] =>
    let (list, result, body) ← definition parameters result body
    let index ← declare (← symbolOf name) .function
    describe index (mk [.tok "define-fun", list, result, body])
    pure (none, logic)
  | "define-fun-rec", [name, parameters, result, body] =>
    -- A recursive definition sees its own name.
    let index ← declare (← symbolOf name) .function
    let (list, result, body) ← definition parameters result body
    describe index (mk [.tok "define-fun", list, result, body])
    pure (none, logic)
  | "define-funs-rec", [declarations, bodies] =>
    let declarations ← itemsOf declarations
    let bodies ← itemsOf bodies
    if declarations.length != bodies.length then throw "another number of bodies"
    let mut indices := #[]
    for declaration in declarations do
      match declaration with
      | .list [name, _, _] => indices := indices.push (← declare (← symbolOf name) .function)
      | _ => throw "no function declaration"
    for (declaration, body, index) in declarations.zip (bodies.zip indices.toList) do
      match declaration with
      | .list [_, parameters, result] =>
        let (list, result, body) ← definition parameters result body
        describe index (mk [.tok "define-fun", list, result, body])
      | _ => throw "no function declaration"
    pure (none, logic)
  | "declare-datatypes", [sorts, declarations] =>
    let sorts ← itemsOf sorts
    let declarations ← itemsOf declarations
    if sorts.length != declarations.length then throw "another number of declarations"
    let mut declared := #[]
    for srt in sorts do
      match srt with
      | .list [name, .atom arity] =>
        if !isNumeral arity then throw "no arity"
        declared := declared.push (← declare (← symbolOf name) .sort, arity.toNat!)
      | _ => throw "no sort declaration"
    for ((index, arity), declaration) in declared.toList.zip declarations do
      datatype index arity declaration
    pure (none, logic)
  | "declare-datatype", [name, declaration] =>
    let arity ← match ← itemsOf declaration with
      | [.atom "par", parameters, _] => pure (← itemsOf parameters).length
      | _ => pure 0
    let index ← declare (← symbolOf name) .sort
    datatype index arity declaration
    pure (none, logic)
  | "assert", [tm] => pure (some (← termOf tm {}), logic)
  | _, _ =>
    if ["set-info", "set-option", "check-sat", "get-info", "get-model", "get-proof", "get-unsat-core",
        "get-assignment", "get-option", "exit", "echo"].contains head then pure (none, logic)
    else throw "no command of a Printed_Goal"

/-! ### The components of the reference graph -/

partial def symbols : Tree → List Nat → List Nat
  | .sym i, acc => i :: acc
  | .cons a b, acc => symbols a (symbols b acc)
  | _, acc => acc

/-- What is reached from a declared symbol, itself included. -/
partial def reach (edges : Array (List Nat)) (start : Nat) : Array Bool :=
  go [start] ((Array.replicate edges.size false).set! start true)
where
  go : List Nat → Array Bool → Array Bool
    | [], seen => seen
    | v :: work, seen =>
      let (work, seen) := (edges.getD v []).foldl
        (fun (work, seen) w => if seen.getD w true then (work, seen) else (w :: work, seen.set! w true)) (work, seen)
      go work seen

/-- The components and the names: a component is the declared symbols
that reach each other, in the order of kind letter and source name; a
component is named after those that it refers to. -/
def findNames (P : Goal) : Asg := Id.run do
  let decls := P.decls.toArray
  let n := decls.size
  let edges := decls.map fun d => symbols d.body []
  let reached := (Array.range n).map fun i => reach edges i
  let key (i : Nat) : String × String := (Kind.letter (decls.getD i default).kind, (decls.getD i default).name)
  let lt (i j : Nat) : Bool := let (a, b) := key i; let (c, d) := key j; a < c || (a == c && b < d)
  let mut comp : Array (List Nat) := Array.replicate n []
  let mut pos : Array Nat := Array.replicate n 0
  let mut heads : Array (Nat × Nat) := #[]
  for i in [0:n] do
    let row := reached.getD i #[]
    let members := ((Array.range n).filter fun j => row.getD j false && (reached.getD j #[]).getD i false).qsort lt
    comp := comp.set! i members.toList
    pos := pos.set! i ((members.toList.idxOf i))
    if members.getD 0 n == i then
      heads := heads.push ((row.foldl (fun count b => if b then count + 1 else count) 0), i)
  -- A component reaches fewer declared symbols than one that refers to it.
  let order := heads.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
  let mut given : Array String := Array.replicate n ""
  for (_, i) in order do
    let c := comp.getD i []
    let names := given
    let asg : Asg := ⟨fun j => comp.getD j [], fun j => pos.getD j 0, fun j => names.getD j ""⟩
    let ms := members P asg c
    let mut k := 0
    for j in c do
      given := given.set! j (nameOf (.sym P.driver P.pipeline ms k))
      k := k + 1
  let names := given
  return ⟨fun j => comp.getD j [], fun j => pos.getD j 0, fun j => names.getD j ""⟩

/-! ### The request -/

/-- A command or a comment between two commands. -/
inductive Item where
  | command (t : T)
  | comment (text : String)

partial def atomsOf : T → List String → List String
  | .atom a, acc => a :: acc
  | .list items, acc => items.foldr atomsOf acc

def digits (s : List Char) : Bool := !s.isEmpty && s.all Char.isDigit

/-- The form of the name of a bound var in a canonical formula. -/
def boundName (s : String) : Bool :=
  match s.toList with
  | 'v' :: rest =>
    match rest.span (· != '_') with
    | (depth, '_' :: index) => digits depth && digits index
    | _ => false
  | _ => false

def canonicalName (s : String) : Bool :=
  match s.toList with
  | 'd' :: 'p' :: '_' :: k :: '_' :: rest =>
    "sfhgp".toList.contains k && rest.length == 52 && rest.all fun c => base32Alphabet.contains c
  | _ => false

def lessTriple (a b : String × String × String) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))

/-- The names of a Printed_Goal as a text: the logic, a line for each
declared symbol, a line for each Assertion and Partition_Assumption with
its canonical formula, and the name of the Negated_Goal_Assertion. -/
def canonText (driver pipeline path task : String) (items : List Item) (partitions : List T) : Except String String := do
  let tokens := items.foldr (fun item acc => match item with | .command t => atomsOf t acc | .comment _ => acc)
    (partitions.foldr atomsOf [])
  if tokens.any fun a => boundName a || canonicalName a then throw "a token of the form of a name"
  let run : M (Option String × Array (Tree × Bool) × List Tree) := do
    let mut logic := none
    let mut assertions := #[]
    let mut marked := false
    for item in items do
      match item with
      | .comment text => marked := marked || text.startsWith "; Goal "
      | .command t =>
        let (assertion, now) ← command t logic
        logic := now
        if let some formula := assertion then assertions := assertions.push (formula, marked)
        marked := false
    let partitions ← partitions.mapM fun tm => termOf tm {}
    pure (logic, assertions, partitions)
  let ((logic, assertions, partitions), st) ← run.run {}
  if (assertions.filter (·.2)).size != 1 then throw "not one Assertion in the goal marker form"
  let P : Goal := ⟨driver, pipeline, st.decls.toList⟩
  let some asg := assign nameOf P findNames | throw "the names are not those of the components"
  let mut out := s!"logic {logic.getD ""}\n"
  let lines := (Array.range st.decls.size).map fun i =>
    let d := st.decls.getD i default
    (Kind.letter d.kind, d.name, asg.given i)
  for (letter, source, name) in lines.qsort lessTriple do
    out := out ++ s!"{letter} {source} {name}\n"
  let mut goal := ""
  for (tree, marked) in assertions do
    let kind := if marked then AKind.goal path task else .hypothesis
    let name := assertionName nameOf P asg kind tree
    if marked then goal := name
    out := out ++ s!"{name} {printD (formula asg tree)}\n"
  for tree in partitions do
    out := out ++ s!"{assertionName nameOf P asg .partition tree} {printD (formula asg tree)}\n"
  pure (out ++ s!"goal {goal}")

end DP.Ref.Canon

/-
The logic that the labels speak about (AS-12): many-sorted first-order
logic with the parts of SMT-LIB that the printed Goals use, its models,
satisfaction, entailment and derivations; and the world of tools around
it, as far as `verdict_sound` needs it.

A Goal is printed to a problem: a signature and a list of assertions. A
problem is unsatisfiable when no model of its signature makes every
assertion true. A signature has

- declared sorts, functions and constants (`declare-sort`, `declare-fun`,
  `declare-const`);
- sort definitions (`define-sort`): two names for one domain;
- defined symbols (`define-fun`) and recursive definitions
  (`define-fun-rec`, `define-funs-rec`): a model satisfies the defining
  equation at every well-sorted argument list;
- datatypes (`declare-datatypes`): every value of the sort is built by
  exactly one constructor from its arguments, which the selectors give
  back, and no value is built from itself;
- the logic of the problem: integers, interpreted as the integers, and
  reals, which Lean's own library does not have and which are therefore
  axiomatized as an ordered field.

Underspecified operations are the model's choice, as in SMT-LIB 2.6:
integer `div` and `mod` by zero and real `/` by zero are constrained only
to give a value of the sort. `DP/ModelSanity.lean` shows that this is so,
and that the definition of a model is not empty.

Sorts are many, the carrier is one: a model has a single carrier and a
domain for each sort, and a quantifier ranges over the domain of its
sort. Formulas are terms of sort `Bool`, as in SMT-LIB.

Solvers and checkers are real programs whose behaviour the System does
not control: the world only names what they did.
-/

namespace DP

/-- A sort, by its closed printed form, for example `Int` or
`(Array Int Bool)`. -/
abbrev Srt := String

/-- A function symbol or constant. -/
abbrev Sym := String

mutual
/-- Terms. Formulas are the terms of sort `Bool`. -/
inductive Term where
  | var (x : Nat)
  | app (f : Sym) (args : Args)
  | int (n : Int)
  | tru
  | fls
  | not (t : Term)
  | and (a b : Term)
  | or (a b : Term)
  | imp (a b : Term)
  | eq (a b : Term)
  | ite (c a b : Term)
  | all (x : Nat) (s : Srt) (body : Term)
  | ex (x : Nat) (s : Srt) (body : Term)
/-- Argument lists. -/
inductive Args where
  | nil
  | cons (t : Term) (ts : Args)
end

/-- `define-fun`, and one member of `define-fun-rec` or `define-funs-rec`. -/
structure Definition where
  name : Sym
  /-- The parameters: variable and sort. -/
  params : List (Nat × Srt)
  result : Srt
  body : Term

/-- A constructor of a datatype with its selectors and their sorts. -/
structure Constructor where
  name : Sym
  selectors : List (Sym × Srt)

structure Datatype where
  name : Srt
  constructors : List Constructor

structure Signature where
  /-- `declare-sort`. -/
  sorts : List Srt
  /-- `define-sort`: the new name and the sort that it stands for. -/
  sortDefs : List (Srt × Srt)
  /-- `declare-fun` and `declare-const`: symbol, argument sorts, result sort. -/
  funs : List (Sym × List Srt × Srt)
  /-- `define-fun`. -/
  defs : List Definition
  /-- `define-fun-rec` and `define-funs-rec`: one list per command. -/
  recs : List (List Definition)
  /-- `declare-datatypes`. -/
  datatypes : List Datatype
  /-- The logic has the theory of integers. -/
  ints : Bool
  /-- The logic has the theory of reals. -/
  reals : Bool

/-- A problem as a solver or a checker reads it. -/
structure Problem where
  sig : Signature
  assertions : List Term

/-! ### Interpretations -/

/-- An interpretation over a carrier `D`. -/
structure Interp (D : Type) where
  /-- The domain of a sort. -/
  dom : Srt → D → Prop
  fn : Sym → List D → D
  tt : D
  ff : D
  /-- The value of an integer numeral. -/
  ofInt : Int → D

def update {D : Type} (ρ : Nat → D) (x : Nat) (d : D) : Nat → D :=
  fun y => if y = x then d else ρ y

noncomputable section
open Classical

mutual
/-- The value of a term under an assignment of its free variables. -/
def eval {D : Type} (I : Interp D) : (Nat → D) → Term → D
  | ρ, .var x => ρ x
  | ρ, .app f args => I.fn f (evalArgs I ρ args)
  | _, .int n => I.ofInt n
  | _, .tru => I.tt
  | _, .fls => I.ff
  | ρ, .not t => if eval I ρ t = I.tt then I.ff else I.tt
  | ρ, .and a b => if eval I ρ a = I.tt ∧ eval I ρ b = I.tt then I.tt else I.ff
  | ρ, .or a b => if eval I ρ a = I.tt ∨ eval I ρ b = I.tt then I.tt else I.ff
  | ρ, .imp a b => if eval I ρ a = I.tt → eval I ρ b = I.tt then I.tt else I.ff
  | ρ, .eq a b => if eval I ρ a = eval I ρ b then I.tt else I.ff
  | ρ, .ite c a b => if eval I ρ c = I.tt then eval I ρ a else eval I ρ b
  | ρ, .all x s body => if ∀ d, I.dom s d → eval I (update ρ x d) body = I.tt then I.tt else I.ff
  | ρ, .ex x s body => if ∃ d, I.dom s d ∧ eval I (update ρ x d) body = I.tt then I.tt else I.ff
def evalArgs {D : Type} (I : Interp D) : (Nat → D) → Args → List D
  | _, .nil => []
  | ρ, .cons t ts => eval I ρ t :: evalArgs I ρ ts
end

end

/-- The formula is true. -/
def holds {D : Type} (I : Interp D) (ρ : Nat → D) (t : Term) : Prop := eval I ρ t = I.tt

/-! ### Models of a signature -/

/-- Two lists of one length whose members are related in order. -/
def Pointwise {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Pointwise R as bs
  | _, _ => False

/-- The values are of the sorts, in order. -/
def WellSorted {D : Type} (I : Interp D) (sorts : List Srt) (ds : List D) : Prop :=
  Pointwise (fun s d => I.dom s d) sorts ds

/-- The assignment of parameters to arguments. -/
def bind {D : Type} (ρ : Nat → D) : List Nat → List D → Nat → D
  | x :: xs, d :: ds => bind (update ρ x d) xs ds
  | _, _ => ρ

/-- The defining equation of a symbol holds at every well-sorted argument
list, and the value is of the result sort. A recursive definition is this
equation too: a model is a solution of it. -/
def DefHolds {D : Type} (I : Interp D) (d : Definition) : Prop :=
  ∀ ds, WellSorted I (d.params.map (·.2)) ds →
    I.dom d.result (I.fn d.name ds) ∧
    ∀ ρ, I.fn d.name ds = eval I (bind ρ (d.params.map (·.1)) ds) d.body

/-- The values of a datatype are freely built by its constructors. What a
selector gives for a value of another constructor is the model's choice. -/
structure DatatypeHolds {D : Type} (I : Interp D) (dt : Datatype) : Prop where
  constructs : ∀ c, c ∈ dt.constructors → ∀ ds, WellSorted I (c.selectors.map (·.2)) ds →
    I.dom dt.name (I.fn c.name ds)
  selects : ∀ c, c ∈ dt.constructors → ∀ ds, WellSorted I (c.selectors.map (·.2)) ds →
    Pointwise (fun sel v => I.fn sel.1 [I.fn c.name ds] = v) c.selectors ds
  disjoint : ∀ c c', c ∈ dt.constructors → c' ∈ dt.constructors → c.name ≠ c'.name →
    ∀ ds ds', I.fn c.name ds ≠ I.fn c'.name ds'
  exhaustive : ∀ d, I.dom dt.name d →
    ∃ c, c ∈ dt.constructors ∧ ∃ ds, WellSorted I (c.selectors.map (·.2)) ds ∧ d = I.fn c.name ds
  /-- No value is built from itself: values have a depth that every
  construction step raises. -/
  wellFounded : ∃ depth : D → Nat, ∀ c, c ∈ dt.constructors →
    ∀ ds, WellSorted I (c.selectors.map (·.2)) ds →
    ∀ v, v ∈ ds → I.dom dt.name v → depth v < depth (I.fn c.name ds)

/-- The total binary operations of the integers. -/
def intBin : List (Sym × (Int → Int → Int)) :=
  [("+", fun a b => a + b), ("-", fun a b => a - b), ("*", fun a b => a * b)]

/-- The comparisons of the integers. -/
def intRel : List (Sym × (Int → Int → Bool)) :=
  [("<=", fun a b => decide (a ≤ b)), ("<", fun a b => decide (a < b)),
   (">=", fun a b => decide (b ≤ a)), (">", fun a b => decide (b < a))]

/-- The theory of integers. `div` and `mod` are those of SMT-LIB for a
divisor that is not zero (`x = y * div x y + mod x y`, `0 ≤ mod x y < |y|`);
for the divisor zero they are only integers. -/
structure IntsHold {D : Type} (I : Interp D) : Prop where
  carrier : ∀ d, I.dom "Int" d ↔ ∃ n, d = I.ofInt n
  injective : ∀ a b, I.ofInt a = I.ofInt b → a = b
  bin : ∀ f op, (f, op) ∈ intBin → ∀ a b, I.fn f [I.ofInt a, I.ofInt b] = I.ofInt (op a b)
  rel : ∀ f r, (f, r) ∈ intRel →
    ∀ a b, I.fn f [I.ofInt a, I.ofInt b] = if r a b = true then I.tt else I.ff
  neg : ∀ a, I.fn "-" [I.ofInt a] = I.ofInt (-a)
  abs : ∀ a, I.fn "abs" [I.ofInt a] = I.ofInt (Int.natAbs a)
  div : ∀ a b, b ≠ 0 → I.fn "div" [I.ofInt a, I.ofInt b] = I.ofInt (Int.ediv a b)
  mod : ∀ a b, b ≠ 0 → I.fn "mod" [I.ofInt a, I.ofInt b] = I.ofInt (Int.emod a b)
  div_zero : ∀ a, I.dom "Int" (I.fn "div" [I.ofInt a, I.ofInt 0])
  mod_zero : ∀ a, I.dom "Int" (I.fn "mod" [I.ofInt a, I.ofInt 0])

/-- The theory of reals, as the axioms of an ordered field over the
domain of `Real`, with the integers mapped into it by `to_real`. `/` by
zero is only a real. -/
structure RealsHold {D : Type} (I : Interp D) : Prop where
  closed : ∀ f, f ∈ ["+", "-", "*", "/"] → ∀ x y, I.dom "Real" x → I.dom "Real" y →
    I.dom "Real" (I.fn f [x, y])
  neg_closed : ∀ x, I.dom "Real" x → I.dom "Real" (I.fn "-" [x])
  zero : I.dom "Real" (I.fn "0.0" [])
  one : I.dom "Real" (I.fn "1.0" [])
  zero_ne_one : I.fn "0.0" [] ≠ I.fn "1.0" []
  add_comm : ∀ x y, I.dom "Real" x → I.dom "Real" y → I.fn "+" [x, y] = I.fn "+" [y, x]
  add_assoc : ∀ x y z, I.dom "Real" x → I.dom "Real" y → I.dom "Real" z →
    I.fn "+" [I.fn "+" [x, y], z] = I.fn "+" [x, I.fn "+" [y, z]]
  add_zero : ∀ x, I.dom "Real" x → I.fn "+" [x, I.fn "0.0" []] = x
  add_neg : ∀ x, I.dom "Real" x → I.fn "+" [x, I.fn "-" [x]] = I.fn "0.0" []
  sub : ∀ x y, I.dom "Real" x → I.dom "Real" y → I.fn "-" [x, y] = I.fn "+" [x, I.fn "-" [y]]
  mul_comm : ∀ x y, I.dom "Real" x → I.dom "Real" y → I.fn "*" [x, y] = I.fn "*" [y, x]
  mul_assoc : ∀ x y z, I.dom "Real" x → I.dom "Real" y → I.dom "Real" z →
    I.fn "*" [I.fn "*" [x, y], z] = I.fn "*" [x, I.fn "*" [y, z]]
  mul_one : ∀ x, I.dom "Real" x → I.fn "*" [x, I.fn "1.0" []] = x
  distrib : ∀ x y z, I.dom "Real" x → I.dom "Real" y → I.dom "Real" z →
    I.fn "*" [x, I.fn "+" [y, z]] = I.fn "+" [I.fn "*" [x, y], I.fn "*" [x, z]]
  /-- Division by a real that is not zero. -/
  div : ∀ x y, I.dom "Real" x → I.dom "Real" y → y ≠ I.fn "0.0" [] →
    I.fn "*" [y, I.fn "/" [x, y]] = x
  le_bool : ∀ x y, I.dom "Real" x → I.dom "Real" y →
    I.fn "<=" [x, y] = I.tt ∨ I.fn "<=" [x, y] = I.ff
  le_refl : ∀ x, I.dom "Real" x → I.fn "<=" [x, x] = I.tt
  le_antisymm : ∀ x y, I.dom "Real" x → I.dom "Real" y →
    I.fn "<=" [x, y] = I.tt → I.fn "<=" [y, x] = I.tt → x = y
  le_trans : ∀ x y z, I.dom "Real" x → I.dom "Real" y → I.dom "Real" z →
    I.fn "<=" [x, y] = I.tt → I.fn "<=" [y, z] = I.tt → I.fn "<=" [x, z] = I.tt
  le_total : ∀ x y, I.dom "Real" x → I.dom "Real" y →
    I.fn "<=" [x, y] = I.tt ∨ I.fn "<=" [y, x] = I.tt
  add_le : ∀ x y z, I.dom "Real" x → I.dom "Real" y → I.dom "Real" z →
    I.fn "<=" [x, y] = I.tt → I.fn "<=" [I.fn "+" [x, z], I.fn "+" [y, z]] = I.tt
  mul_nonneg : ∀ x y, I.dom "Real" x → I.dom "Real" y →
    I.fn "<=" [I.fn "0.0" [], x] = I.tt → I.fn "<=" [I.fn "0.0" [], y] = I.tt →
    I.fn "<=" [I.fn "0.0" [], I.fn "*" [x, y]] = I.tt
  lt : ∀ x y, I.dom "Real" x → I.dom "Real" y →
    (I.fn "<" [x, y] = I.tt ↔ I.fn "<=" [x, y] = I.tt ∧ x ≠ y)
  to_real : ∀ n, I.dom "Real" (I.fn "to_real" [I.ofInt n])
  to_real_zero : I.fn "to_real" [I.ofInt 0] = I.fn "0.0" []
  to_real_one : I.fn "to_real" [I.ofInt 1] = I.fn "1.0" []
  to_real_add : ∀ a b, I.fn "to_real" [I.ofInt (a + b)] =
    I.fn "+" [I.fn "to_real" [I.ofInt a], I.fn "to_real" [I.ofInt b]]

/-- The interpretation is a model of the signature. -/
structure Models {D : Type} (I : Interp D) (sig : Signature) : Prop where
  tt_ne_ff : I.tt ≠ I.ff
  bool : ∀ d, I.dom "Bool" d ↔ d = I.tt ∨ d = I.ff
  /-- No sort is empty. -/
  inhabited : ∀ s, ∃ d, I.dom s d
  sortDefs : ∀ a b, (a, b) ∈ sig.sortDefs → ∀ d, I.dom a d ↔ I.dom b d
  funs : ∀ f args res, (f, args, res) ∈ sig.funs → ∀ ds, WellSorted I args ds → I.dom res (I.fn f ds)
  defs : ∀ d, d ∈ sig.defs → DefHolds I d
  recs : ∀ group, group ∈ sig.recs → ∀ d, d ∈ group → DefHolds I d
  datatypes : ∀ dt, dt ∈ sig.datatypes → DatatypeHolds I dt
  ints : sig.ints = true → IntsHold I
  reals : sig.reals = true → RealsHold I

/-! ### Satisfaction and entailment -/

/-- The assertions have a model. -/
def Sat (p : Problem) : Prop :=
  ∃ (D : Type) (I : Interp D) (ρ : Nat → D), Models I p.sig ∧ ∀ a, a ∈ p.assertions → holds I ρ a

/-- The assertions have no model. -/
def Unsat (p : Problem) : Prop := ¬ Sat p

/-- Every model of the signature that makes the formulas of `A` true
makes `t` true. -/
def Entails (sig : Signature) (A : List Term) (t : Term) : Prop :=
  ∀ (D : Type) (I : Interp D), Models I sig → ∀ ρ, (∀ a, a ∈ A → holds I ρ a) → holds I ρ t

theorem holds_imp {D : Type} {I : Interp D} (h : I.tt ≠ I.ff) (ρ : Nat → D) (a b : Term) :
    holds I ρ (.imp a b) ↔ (holds I ρ a → holds I ρ b) := by
  unfold holds
  simp only [eval]
  constructor
  · intro hi
    apply Classical.byContradiction
    intro hn
    rw [if_neg hn] at hi
    exact h hi.symm
  · intro hi
    rw [if_pos hi]

theorem not_holds_fls {D : Type} {I : Interp D} (h : I.tt ≠ I.ff) (ρ : Nat → D) :
    ¬ holds I ρ .fls := by
  unfold holds
  simp only [eval]
  exact fun e => h e.symm

/-! ### Derivations -/

/-- An inference rule: from the premises, the conclusion. -/
structure Rule where
  premises : List Term
  conclusion : Term

/-- A rule is valid for a signature when its conclusion is true wherever
its premises are. The rules of a proof calculus are of this kind; that
the rules of the pinned checker's signature files are, is part of what
the hypothesis `CheckerSound` stands for (TB-3, TB-4, TB-11). -/
def Rule.Valid (sig : Signature) (r : Rule) : Prop :=
  ∀ (D : Type) (I : Interp D), Models I sig → ∀ ρ,
    (∀ p, p ∈ r.premises → holds I ρ p) → holds I ρ r.conclusion

/-- A derivation of a formula from open assumptions: by assumption, by a
valid rule from derived premises, and by discharging an assumption of a
scope. -/
inductive Derives (sig : Signature) : List Term → Term → Prop where
  | assume {A : List Term} {t : Term} : t ∈ A → Derives sig A t
  | rule {A : List Term} (r : Rule) : r.Valid sig → (∀ p, p ∈ r.premises → Derives sig A p) →
      Derives sig A r.conclusion
  | discharge {A : List Term} {a t : Term} : Derives sig (a :: A) t → Derives sig A (.imp a t)

/-- What is derived from assumptions is entailed by them. -/
theorem derives_sound {sig : Signature} {A : List Term} {t : Term} (h : Derives sig A t) :
    Entails sig A t := by
  induction h with
  | assume hin => exact fun _ _ _ _ hA => hA _ hin
  | rule r hvalid _ ih =>
    intro D I hm ρ hA
    exact hvalid D I hm ρ (fun p hp => ih p hp D I hm ρ hA)
  | discharge _ ih =>
    intro D I hm ρ hA
    rw [holds_imp hm.tt_ne_ff]
    intro ha
    apply ih D I hm ρ
    intro x hx
    cases hx with
    | head => exact ha
    | tail _ hx => exact hA x hx

/-- A derivation of false from assertions of a problem shows that the
problem has no model: the soundness of derivations. -/
theorem derives_false_unsat (p : Problem) (A : List Term) (hsub : ∀ a, a ∈ A → a ∈ p.assertions)
    (h : Derives p.sig A .fls) : Unsat p := by
  intro ⟨D, I, ρ, hm, hall⟩
  exact not_holds_fls hm.tt_ne_ff ρ (derives_sound h D I hm ρ (fun a ha => hall a (hsub a ha)))

/-! ### The world of tools -/

/-- The parts of the world that a Session cannot compute for itself. -/
structure World where
  /-- Hashes of problems (Task_Hashes). -/
  Hash : Type
  /-- A solver: prover, version, binary and option list. -/
  Solver : Type
  /-- A certificate. -/
  Cert : Type
  hash : Problem → Hash
  /-- The solver ran on the problem and reported a proof. -/
  Proves : Solver → Problem → Prop
  /-- The open assumptions of the certificate. -/
  assumptions : Cert → List Term

/-- A printed problem. -/
abbrev World.Problem (_ : World) : Type := DP.Problem

/-- The assertions of the problem have no model. -/
def World.Unsat (_ : World) (p : DP.Problem) : Prop := DP.Unsat p

/-- The certificate is a derivation of false whose open assumptions are
assertions of the problem. -/
def World.Refutes (W : World) (c : W.Cert) (p : DP.Problem) : Prop :=
  (∀ a, a ∈ W.assumptions c → a ∈ p.assertions) ∧ Derives p.sig (W.assumptions c) .fls

/-- What a certificate refutes has no model. A theorem of the logic, not
a hypothesis about a tool. -/
theorem World.refutes_unsat (W : World) (c : W.Cert) (p : DP.Problem) (h : W.Refutes c p) :
    W.Unsat p :=
  derives_false_unsat p (W.assumptions c) h.1 h.2

end DP

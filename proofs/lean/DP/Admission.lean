/-
The admission rule for Lemmas (R3.4; design C9), in two parts.

The first part is about the logic of `DP/Model.lean` (AS-12): a Lemma that
follows from formulas of the source problem follows from the target
problem when those formulas are in the target problem and the
declarations that the entailment rests on are the same on both sides
(`admission_sound`, P3.4.1), and a sequence of Lemmas whose used Lemmas
precede them follows from the target problem one after the other
(`admission_sound_seq`, P3.4.5).

The second part is the reference definition of the function `admit` over
the facts that the Rust `admit` of `crates/dp-core/src/admission.rs`
reads, which `dp-lean-ref` runs (P3.4.3), with what an admission says of
those facts (`partition_local`, P3.4.2, and the premises of the first
part as far as names can state them).

Nothing of a label rests on these theorems: the certificate of a
Lemma_Dependent_Result is checked against the local print of its Goal
(R5.3). `DP/Verdict.lean` does not import this file.

What `admission_sound` assumes of the source side is `Expands`: the
declarations of the source that are outside the shared part do not
constrain it. Without that the statement is false: a source Printed_Goal
with a recursive definition that no model satisfies entails every
formula. Within one Goal_Version and one Driver and
Transformation_Pipeline, source and target have the same Printed_Goal, the
shared part is all of it, and nothing is assumed
(`admission_sound_within`).
-/
import DP.Model

namespace DP.Admission

open DP

/-! ### The shared part of two signatures -/

/-- `s` is a part of `t`: every definition, recursive definition, sort
definition, datatype and declared function of `s` is one of `t`, as it
stands, and `t` has the theories of `s`. Two Printed_Goals that both have
`s` as a part have identical declarations for every symbol of `s`. -/
structure Part (s t : Signature) : Prop where
  sortDefs : ∀ x, x ∈ s.sortDefs → x ∈ t.sortDefs
  funs : ∀ x, x ∈ s.funs → x ∈ t.funs
  defs : ∀ x, x ∈ s.defs → x ∈ t.defs
  recs : ∀ x, x ∈ s.recs → x ∈ t.recs
  datatypes : ∀ x, x ∈ s.datatypes → x ∈ t.datatypes
  ints : s.ints = true → t.ints = true
  reals : s.reals = true → t.reals = true

theorem Part.refl (s : Signature) : Part s s :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun h => h⟩

/-- A model of a signature is a model of every part of it. -/
theorem models_of_part {D : Type} {I : Interp D} {s t : Signature} (h : Part s t) (hm : Models I t) :
    Models I s where
  tt_ne_ff := hm.tt_ne_ff
  bool := hm.bool
  inhabited := hm.inhabited
  sortDefs := fun a b hab => hm.sortDefs a b (h.sortDefs _ hab)
  funs := fun f args res hf => hm.funs f args res (h.funs _ hf)
  defs := fun d hd => hm.defs d (h.defs _ hd)
  recs := fun g hg => hm.recs g (h.recs _ hg)
  datatypes := fun dt hdt => hm.datatypes dt (h.datatypes _ hdt)
  ints := fun hi => hm.ints (h.ints hi)
  reals := fun hr => hm.reals (h.reals hr)

/-- What a part entails, the whole entails. -/
theorem entails_of_part {s t : Signature} {A : List Term} {x : Term} (h : Part s t)
    (he : Entails s A x) : Entails t A x :=
  fun D I hm ρ hA => he D I (models_of_part h hm) ρ hA

/-- More assumptions entail what fewer do. -/
theorem entails_weaken {s : Signature} {A B : List Term} {x : Term} (hsub : ∀ a, a ∈ A → a ∈ B)
    (he : Entails s A x) : Entails s B x :=
  fun D I hm ρ hB => he D I hm ρ (fun a ha => hB a (hsub a ha))

/-- Every model of `s` can be made a model of `t` without changing which
of the formulas `xs` are true: what `t` declares beyond `s` does not
constrain `s`, as far as `xs` can tell. -/
def Expands (s t : Signature) (xs : List Term) : Prop :=
  ∀ (D : Type) (I : Interp D), Models I s → ∀ ρ : Nat → D,
    ∃ J : Interp D, Models J t ∧ ∀ x, x ∈ xs → (holds J ρ x ↔ holds I ρ x)

theorem Expands.refl (s : Signature) (xs : List Term) : Expands s s xs :=
  fun _ I hm _ => ⟨I, hm, fun _ _ => Iff.rfl⟩

/-- What the source entails, its shared part entails, when the rest of
the source does not constrain that part. -/
theorem entails_shared {source shared : Signature} {deps : List Term} {x : Term}
    (hlocal : Expands shared source (x :: deps)) (he : Entails source deps x) :
    Entails shared deps x := by
  intro D I hm ρ hdeps
  obtain ⟨J, hmJ, hagree⟩ := hlocal D I hm ρ
  have hx : holds J ρ x :=
    he D J hmJ ρ (fun a ha => (hagree a (List.mem_cons_of_mem _ ha)).mpr (hdeps a ha))
  exact (hagree x (List.mem_cons_self ..)).mp hx

/-! ### Hygiene of a formula -/

mutual
/-- Every variable of the term that no quantifier of it binds is one of
`bound`. -/
def closedUnder : List Nat → Term → Bool
  | bound, .var x => bound.contains x
  | bound, .app _ args => closedUnderArgs bound args
  | _, .int _ => true
  | _, .tru => true
  | _, .fls => true
  | bound, .not t => closedUnder bound t
  | bound, .and a b => closedUnder bound a && closedUnder bound b
  | bound, .or a b => closedUnder bound a && closedUnder bound b
  | bound, .imp a b => closedUnder bound a && closedUnder bound b
  | bound, .eq a b => closedUnder bound a && closedUnder bound b
  | bound, .ite c a b => closedUnder bound c && closedUnder bound a && closedUnder bound b
  | bound, .all x _ body => closedUnder (x :: bound) body
  | bound, .ex x _ body => closedUnder (x :: bound) body
def closedUnderArgs : List Nat → Args → Bool
  | _, .nil => true
  | bound, .cons t ts => closedUnder bound t && closedUnderArgs bound ts
end

mutual
/-- The function symbols and constants of a term. -/
def symbols : Term → List Sym
  | .var _ => []
  | .app f args => f :: symbolsArgs args
  | .int _ => []
  | .tru => []
  | .fls => []
  | .not t => symbols t
  | .and a b => symbols a ++ symbols b
  | .or a b => symbols a ++ symbols b
  | .imp a b => symbols a ++ symbols b
  | .eq a b => symbols a ++ symbols b
  | .ite c a b => symbols c ++ symbols a ++ symbols b
  | .all _ _ body => symbols body
  | .ex _ _ body => symbols body
def symbolsArgs : Args → List Sym
  | .nil => []
  | .cons t ts => symbols t ++ symbolsArgs ts
end

/-- The symbols that a signature declares or defines. -/
def declared (s : Signature) : List Sym :=
  s.funs.map (·.1) ++ s.defs.map (·.name) ++ (s.recs.flatMap id).map (·.name)
    ++ s.datatypes.flatMap (fun dt => dt.constructors.flatMap (fun c => c.name :: c.selectors.map (·.1)))

/-- The function symbols of the theories of the model. -/
def theorySymbols : List Sym :=
  ["+", "-", "*", "div", "mod", "abs", "<=", "<", ">=", ">", "/", "to_real", "0.0", "1.0"]

/-- The formula is closed and mentions only symbols that the signature
declares and theory symbols: the hygiene of R3.3, as far as this model
has it. The model has one carrier, in which every term has a value, so
sort checking is no premise here. -/
structure Hygienic (s : Signature) (x : Term) : Prop where
  closed : closedUnder [] x = true
  over : ∀ f, f ∈ symbols x → f ∈ declared s ∨ f ∈ theorySymbols

/-! ### Admission soundness (P3.4.1) -/

/-- What `admit(L, Δ, b)` requires, in the model: the formulas `deps` of
the Dependency_Set are in the target problem `gamma`; the Lemma is
hygienic over the target signature; source and target have the same
logic; and `shared` holds identical declarations of both, which stand
for every symbol that the Lemma and `deps` reach. -/
structure Admits (source target shared : Signature) (deps gamma : List Term) (x : Term) : Prop where
  depsPresent : ∀ d, d ∈ deps → d ∈ gamma
  hygienic : Hygienic target x
  sameInts : source.ints = target.ints
  sameReals : source.reals = target.reals
  identicalSource : Part shared source
  identicalTarget : Part shared target

/-- A problem with an entailed formula added is unsatisfiable only if the
problem is. -/
theorem unsat_of_entailed {s : Signature} {gamma : List Term} {x : Term} (he : Entails s gamma x)
    (hu : Unsat ⟨s, x :: gamma⟩) : Unsat ⟨s, gamma⟩ := by
  intro ⟨D, I, ρ, hm, hall⟩
  apply hu
  refine ⟨D, I, ρ, hm, ?_⟩
  intro a ha
  cases ha with
  | head => exact he D I hm ρ hall
  | tail _ ha => exact hall a ha

/-- Admission soundness (P3.4.1). A Lemma that the formulas `deps` of the
source problem entail in the source signature is entailed by the target
problem in the target signature, when `admit` holds and the declarations
of the source outside the shared part do not constrain it; and the target
problem with the Lemma is then unsatisfiable only if the target problem
is. The proof does not use the hygiene of the Lemma: soundness does not
rest on it (R3.3, Trust). -/
theorem admission_sound {source target shared : Signature} {deps gamma : List Term} {x : Term}
    (hadmit : Admits source target shared deps gamma x)
    (hlocal : Expands shared source (x :: deps))
    (he : Entails source deps x) :
    Entails target gamma x ∧ (Unsat ⟨target, x :: gamma⟩ → Unsat ⟨target, gamma⟩) := by
  have ht : Entails target gamma x :=
    entails_weaken hadmit.depsPresent (entails_of_part hadmit.identicalTarget (entails_shared hlocal he))
  exact ⟨ht, unsat_of_entailed ht⟩

/-- Admission soundness within one Goal_Version and one Driver and
Transformation_Pipeline: source and target have one Printed_Goal, and
nothing is assumed of it. -/
theorem admission_sound_within {s : Signature} {deps gamma : List Term} {x : Term}
    (hadmit : Admits s s s deps gamma x) (he : Entails s deps x) :
    Entails s gamma x ∧ (Unsat ⟨s, x :: gamma⟩ → Unsat ⟨s, gamma⟩) :=
  admission_sound hadmit (Expands.refl s _) he

/-! ### Sequential admission soundness (P3.4.5) -/

/-- A Lemma of a Job with the formulas of its Dependency_Set and of its
used Lemmas, the signature of its source, and the part of it that the
target shares. -/
structure Item where
  formula : Term
  deps : List Term
  used : List Term
  source : Signature
  shared : Signature

/-- The Lemmas `xs`, in the order of their admission into a Job or their
export by it, after the Lemmas `earlier`: each has its Dependency_Set in
the target problem and its used Lemmas among those before it (the
used-Lemma premise, R3.4 criterion 7), is entailed by both in its source
signature, and satisfies the premises of `admission_sound`. -/
def Justified (target : Signature) (gamma : List Term) : List Term → List Item → Prop
  | _, [] => True
  | earlier, x :: rest =>
    (∀ d, d ∈ x.deps → d ∈ gamma) ∧ (∀ u, u ∈ x.used → u ∈ earlier)
      ∧ Part x.shared x.source ∧ Part x.shared target
      ∧ Expands x.shared x.source (x.formula :: (x.deps ++ x.used))
      ∧ Entails x.source (x.deps ++ x.used) x.formula
      ∧ Justified target gamma (x.formula :: earlier) rest

theorem justified_entailed {target : Signature} {gamma : List Term} :
    ∀ (xs : List Item) (earlier : List Term), (∀ e, e ∈ earlier → Entails target gamma e) →
      Justified target gamma earlier xs → ∀ x, x ∈ xs → Entails target gamma x.formula
  | [], _, _, _, _, hx => by cases hx
  | y :: rest, earlier, hearlier, hj, x, hx => by
    obtain ⟨hdeps, hused, _, htarget, hlocal, he, hrest⟩ := hj
    have hy : Entails target gamma y.formula := by
      have h1 : Entails target (y.deps ++ y.used) y.formula :=
        entails_of_part htarget (entails_shared hlocal he)
      intro D I hm ρ hg
      apply h1 D I hm ρ
      intro a ha
      cases List.mem_append.mp ha with
      | inl hd => exact hg a (hdeps a hd)
      | inr hu => exact hearlier a (hused a hu) D I hm ρ hg
    cases hx with
    | head => exact hy
    | tail _ hx =>
      apply justified_entailed rest (y.formula :: earlier) ?_ hrest x hx
      intro e hmem
      cases hmem with
      | head => exact hy
      | tail _ hmem => exact hearlier e hmem

/-- Sequential admission soundness (P3.4.5). For a sequence of Lemmas
admitted into a Job or exported by it, in that order, each with its
Dependency_Set in the target problem and its used Lemmas before it: the
target problem entails every one of them, and the target problem with all
of them is unsatisfiable only if the target problem is. -/
theorem admission_sound_seq {target : Signature} {gamma : List Term} {xs : List Item}
    (h : Justified target gamma [] xs) :
    (∀ x, x ∈ xs → Entails target gamma x.formula)
      ∧ (Unsat ⟨target, xs.map (·.formula) ++ gamma⟩ → Unsat ⟨target, gamma⟩) := by
  have hall : ∀ x, x ∈ xs → Entails target gamma x.formula :=
    justified_entailed xs [] (fun _ he => by cases he) h
  refine ⟨hall, ?_⟩
  intro hu ⟨D, I, ρ, hm, hg⟩
  apply hu
  refine ⟨D, I, ρ, hm, ?_⟩
  intro a ha
  cases List.mem_append.mp ha with
  | inl hl =>
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    exact hall x hx D I hm ρ hg
  | inr hr => exact hg a hr

/-! ### The reference definition of `admit` -/

/-- The kind that a Canonical_Name encodes (R4.1 criterion 5). -/
inductive NameKind where
  | srt | fn | hyp | goal | part
  deriving DecidableEq, Repr

/-- A Canonical_Name: its kind and the number that stands for its text. -/
structure Name where
  kind : NameKind
  id : Nat
  deriving DecidableEq, Repr

/-- A Provenance_Record (R3.2 criterion 1). Numbers stand for hashes,
names and identifiers. -/
structure Prov where
  goalPath : Nat
  goalHash : Nat
  job : Nat
  baseTaskHash : Nat
  partitions : List Name
  logic : Nat
  config : Nat
  driver : Nat
  pipeline : Nat
  binary : Nat
  worker : Nat
  deps : List Name
  used : List Nat
  negGoal : Name
  negGoalInDeps : Bool

structure Symbol where
  name : Nat
  theory : Bool

/-- What was read of a Lemma text against a Canonical_Vocabulary. -/
structure Reading where
  symbols : List Symbol
  quantifier : Bool
  binder : Bool
  annotation : Bool
  freeVariable : Bool
  wellSorted : Bool
  boolean : Bool

structure Lemma where
  id : Nat
  size : Nat
  reading : Option Reading
  prov : Option Prov
  hashed : Nat
  signatureValid : Bool

structure Target where
  goalPath : Nat
  goalHash : Nat
  driver : Nat
  pipeline : Nat
  logic : Nat
  canonFailed : Bool
  vocabulary : List Nat
  items : List Name
  partitioning : Bool
  partitions : List Name
  limit : Nat

structure View where
  registered : List Nat
  revoked : List Nat

inductive Reason where
  | malformed | authentication | hygiene | pipelineMismatch | partition | missingDependency
  | usedLemmaOrder
  deriving DecidableEq, Repr

inductive Decision where
  | admitted
  | rejected (r : Reason)
  deriving DecidableEq, Repr

/-- The record is well-formed (R3.2 criterion 6). -/
def wf (p : Prov) : Bool :=
  (p.negGoalInDeps == p.deps.contains p.negGoal) && (p.negGoal.kind == .goal)
    && p.partitions.all (fun n => n.kind == .part)

def clean (r : Reading) (vocabulary : List Nat) : Bool :=
  r.symbols.all (fun s => s.theory || vocabulary.contains s.name)

/-- Import hygiene (R3.3 criteria 2 to 5). -/
def hygienic (r : Reading) (vocabulary : List Nat) : Bool :=
  clean r vocabulary && !r.quantifier && !r.freeVariable && !r.binder && !r.annotation
    && r.wellSorted && r.boolean

/-- The foreign symbols, which the log of a hygiene rejection lists. -/
def foreignSymbols (r : Reading) (vocabulary : List Nat) : List Nat :=
  (r.symbols.filter (fun s => !s.theory && !vocabulary.contains s.name)).map (·.name)

def partitionsWithin (deps partitions : List Name) : Bool :=
  deps.all (fun d => d.kind != .part || partitions.contains d)

def inProblem (t : Target) (x : Name) : Bool :=
  t.items.contains x || (t.partitioning && t.partitions.contains x)

def depsPresent (p : Prov) (t : Target) : Bool :=
  p.deps.all (inProblem t) && (!p.negGoalInDeps || inProblem t p.negGoal)

def usedAvailable (used admitted exports : List Nat) : Bool :=
  used.all (fun u => admitted.contains u || exports.contains u)

/-- The checks of R3.4 criterion 6 in their order, each with whether it
passes and with the reason category of its failure. -/
def checks (l : Lemma) (p : Prov) (r : Reading) (t : Target) (admitted exports : List Nat) (v : View) :
    List (Bool × Reason) :=
  [ (decide (l.size ≤ t.limit) && wf p && l.id == l.hashed, .malformed),
    (l.signatureValid && v.registered.contains p.worker && !v.revoked.contains p.worker, .authentication),
    (!t.canonFailed, .hygiene),
    (p.driver == t.driver && p.pipeline == t.pipeline && p.logic == t.logic, .pipelineMismatch),
    (hygienic r t.vocabulary, .hygiene),
    (!t.partitioning || partitionsWithin p.deps t.partitions, .partition),
    (!((p.goalPath != t.goalPath || p.goalHash != t.goalHash) && p.negGoalInDeps), .missingDependency),
    (depsPresent p t, .missingDependency),
    (usedAvailable p.used admitted exports, .usedLemmaOrder) ]

/-- The first check that fails decides, with its reason category (P3.4.9);
when none fails, the Lemma is admitted (P3.4.8). -/
def first : List (Bool × Reason) → Decision
  | [] => .admitted
  | (ok, reason) :: rest => if ok then first rest else .rejected reason

/-- The admission rule (R3.4; design C9). -/
def admit (l : Lemma) (t : Target) (admitted exports : List Nat) (v : View) : Decision :=
  match l.prov, l.reading with
  | some p, some r => first (checks l p r t admitted exports v)
  | _, _ => .rejected .malformed

theorem first_admitted (cs : List (Bool × Reason)) :
    first cs = .admitted ↔ ∀ c, c ∈ cs → c.1 = true := by
  induction cs with
  | nil => simp [first]
  | cons c rest ih =>
    obtain ⟨ok, reason⟩ := c
    cases ok <;> simp [first, ih]

/-- An admitted Lemma has a record and a reading, and passes every check. -/
theorem admit_admitted {l : Lemma} {t : Target} {admitted exports : List Nat} {v : View}
    (h : admit l t admitted exports v = .admitted) :
    ∃ p r, l.prov = some p ∧ l.reading = some r
      ∧ ∀ c, c ∈ checks l p r t admitted exports v → c.1 = true := by
  unfold admit at h
  split at h
  · next p r hp hr => exact ⟨p, r, hp, hr, (first_admitted _).mp h⟩
  · cases h

/-- Partition locality (P3.4.2). Where partitioning is enabled, a Lemma
whose Dependency_Set has a Partition_Assumption that is not one of the
target Job's is not admitted. -/
theorem partition_local {l : Lemma} {t : Target} {admitted exports : List Nat} {v : View} {p : Prov}
    {c : Name} (hp : l.prov = some p) (hon : t.partitioning = true) (hc : c ∈ p.deps)
    (hkind : c.kind = .part) (hnot : c ∉ t.partitions) :
    admit l t admitted exports v ≠ .admitted := by
  intro h
  obtain ⟨p', r, hp', _, hall⟩ := admit_admitted h
  rw [hp] at hp'
  cases hp'
  have hcheck := hall (!t.partitioning || partitionsWithin p.deps t.partitions, .partition)
    (by simp [checks])
  simp [hon, partitionsWithin] at hcheck
  have := hcheck c hc
  simp [hkind] at this
  exact hnot this

/-- The Dependency_Set of an admitted Lemma is in the target problem,
each name with the kind that it encodes (R3.4 criteria 1 and 2): the
premise `depsPresent` of `admission_sound`, on names. -/
theorem admit_deps_present {l : Lemma} {t : Target} {admitted exports : List Nat} {v : View} {p : Prov}
    (hp : l.prov = some p) (h : admit l t admitted exports v = .admitted) :
    ∀ d, d ∈ p.deps → d ∈ t.items ∨ (t.partitioning = true ∧ d ∈ t.partitions) := by
  obtain ⟨p', r, hp', _, hall⟩ := admit_admitted h
  rw [hp] at hp'
  cases hp'
  have hcheck := hall (depsPresent p t, .missingDependency) (by simp [checks])
  intro d hd
  simp [depsPresent, inProblem] at hcheck
  exact hcheck.1 d hd

/-- Every used Lemma of an admitted Lemma was admitted before it or
exported by the target Job (R3.4 criterion 7): the used-Lemma premise of
`admission_sound_seq`, on identifiers. -/
theorem admit_used_available {l : Lemma} {t : Target} {admitted exports : List Nat} {v : View}
    {p : Prov} (hp : l.prov = some p) (h : admit l t admitted exports v = .admitted) :
    ∀ u, u ∈ p.used → u ∈ admitted ∨ u ∈ exports := by
  obtain ⟨p', r, hp', _, hall⟩ := admit_admitted h
  rw [hp] at hp'
  cases hp'
  have hcheck := hall (usedAvailable p.used admitted exports, .usedLemmaOrder) (by simp [checks])
  intro u hu
  simp [usedAvailable] at hcheck
  exact hcheck u hu

/-- An admitted Lemma has the logic, the Driver and the
Transformation_Pipeline of the target (R3.4 criterion 4, P3.4.6): the
premise of equal logics of `admission_sound`. -/
theorem admit_same_pipeline {l : Lemma} {t : Target} {admitted exports : List Nat} {v : View}
    {p : Prov} (hp : l.prov = some p) (h : admit l t admitted exports v = .admitted) :
    p.driver = t.driver ∧ p.pipeline = t.pipeline ∧ p.logic = t.logic := by
  obtain ⟨p', r, hp', _, hall⟩ := admit_admitted h
  rw [hp] at hp'
  cases hp'
  have hcheck := hall (p.driver == t.driver && p.pipeline == t.pipeline && p.logic == t.logic,
    .pipelineMismatch) (by simp [checks])
  simpa [and_assoc] using hcheck

end DP.Admission

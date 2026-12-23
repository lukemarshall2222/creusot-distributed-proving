/-
Partitioning (R3.5, R5.2): covers, split trees, the composition of the
leaf proofs, and the Verdicts of partitioned Goals in the trace model.

A Partition tree splits a Goal on literals. A leaf is one Partition; its
cube is the list of the literals on the path to it, negated on the
negative branches (`PA(p)`). Here a cube has the literal that was split on
last at its head; which order a cube is written in is no part of what it
says.

- `partition_sound` (P3.5.1): where the cubes cover and every leaf
  problem `Γ ∪ {¬φ} ∪ c` has no model, `Γ ⊨ φ`.
- `split_tree_covers` (P3.5.6): the cubes of a split tree always cover.
- `compose_partition_sound` (P5.2.7): the leaf proofs, each with what
  `compose` takes for its leaf, put together with one scope per
  Partition_Assumption and one excluded-middle step per internal node,
  are a derivation of false from the assertions of the Goal alone.
- `verdict_sound_partition` (P3.5.9): in the trace model with recorded
  trees, Partition Results and leaf-Result sets, a certified Verdict has
  unsatisfiable assertions, from `CheckerSound` and `NoCollision` alone.

Nothing of the main library imports this file (`ci/lean-partition`).
-/
import DP.Compose
import DP.Verdict

namespace DP

/-! ### Partition trees and covers -/

/-- A Partition tree: a leaf is a Partition, by its identifier; an internal
node splits on a literal into the branch that adds it and the branch that
adds its negation. -/
inductive Tree where
  | leaf (id : Nat)
  | split (l : Term) (pos neg : Tree)

/-- The cubes of the leaves below a node whose own path is `path`. -/
def Tree.cubesFrom (path : List Term) : Tree → List (List Term)
  | .leaf _ => [path]
  | .split l pos neg => pos.cubesFrom (l :: path) ++ neg.cubesFrom (.not l :: path)

/-- The cubes of the leaves of a tree: `PA(p)` for every Partition `p`. -/
def Tree.cubes (t : Tree) : List (List Term) := t.cubesFrom []

/-- The identifiers of the leaves, in the order of the cubes. -/
def Tree.leaves : Tree → List Nat
  | .leaf id => [id]
  | .split _ pos neg => pos.leaves ++ neg.leaves

/-- The cube of the Partition with this identifier, where the tree has it. -/
def Tree.cubeFrom (path : List Term) (id : Nat) : Tree → Option (List Term)
  | .leaf id' => if id' = id then some path else none
  | .split l pos neg =>
    match pos.cubeFrom (l :: path) id with
    | some c => some c
    | none => neg.cubeFrom (.not l :: path) id

/-- `⊨ c_1 ∨ … ∨ c_n`: in every model and under every assignment, every
literal of one of the cubes is true. -/
def Covers (sig : Signature) (cubes : List (List Term)) : Prop :=
  ∀ (D : Type) (I : Interp D), Models I sig → ∀ ρ, ∃ c, c ∈ cubes ∧ ∀ l, l ∈ c → holds I ρ l

theorem holds_not {D : Type} {I : Interp D} (ρ : Nat → D) (t : Term) (h : ¬ holds I ρ t) :
    holds I ρ (.not t) := by
  unfold holds at h ⊢
  simp only [eval]
  exact if_neg h

/-- The leaf problems of a problem: its assertions with a cube. A cover of
problems without a model leaves the problem itself without one. -/
theorem partition_unsat (p : Problem) (cubes : List (List Term)) (hcov : Covers p.sig cubes)
    (hleaf : ∀ c, c ∈ cubes → Unsat { sig := p.sig, assertions := c ++ p.assertions }) : Unsat p := by
  intro ⟨D, I, ρ, hm, hall⟩
  obtain ⟨c, hc, hlits⟩ := hcov D I hm ρ
  refine hleaf c hc ⟨D, I, ρ, hm, ?_⟩
  intro a ha
  cases List.mem_append.mp ha with
  | inl h => exact hlits a h
  | inr h => exact hall a h

/-- **Cover soundness** (P3.5.1). For any `Γ`, goal `φ` and leaf cubes
that cover: if every `Γ ∪ {¬φ} ∪ c` is unsatisfiable, then `Γ ⊨ φ`. -/
theorem partition_sound (sig : Signature) (Γ : List Term) (φ : Term) (cubes : List (List Term))
    (hcov : Covers sig cubes)
    (hleaf : ∀ c, c ∈ cubes → Unsat { sig := sig, assertions := c ++ (.not φ :: Γ) }) :
    Entails sig Γ φ := by
  intro D I hm ρ hΓ
  apply Classical.byContradiction
  intro hn
  refine partition_unsat { sig := sig, assertions := .not φ :: Γ } cubes hcov hleaf ⟨D, I, ρ, hm, ?_⟩
  intro a ha
  cases ha with
  | head => exact holds_not ρ φ hn
  | tail _ ha => exact hΓ a ha

theorem cubesFrom_covers {D : Type} (I : Interp D) (ρ : Nat → D) :
    ∀ (t : Tree) (path : List Term), (∀ l, l ∈ path → holds I ρ l) →
      ∃ c, c ∈ t.cubesFrom path ∧ ∀ l, l ∈ c → holds I ρ l
  | .leaf _, path, hp => ⟨path, List.mem_singleton.mpr rfl, hp⟩
  | .split l pos neg, path, hp => by
    simp only [Tree.cubesFrom]
    by_cases hl : holds I ρ l
    · obtain ⟨c, hc, hlits⟩ := cubesFrom_covers I ρ pos (l :: path) (by
        intro x hx
        cases hx with
        | head => exact hl
        | tail _ hx => exact hp x hx)
      exact ⟨c, List.mem_append.mpr (Or.inl hc), hlits⟩
    · obtain ⟨c, hc, hlits⟩ := cubesFrom_covers I ρ neg (.not l :: path) (by
        intro x hx
        cases hx with
        | head => exact holds_not ρ l hl
        | tail _ hx => exact hp x hx)
      exact ⟨c, List.mem_append.mpr (Or.inr hc), hlits⟩

/-- **Split trees cover** (P3.5.6). For any Partition tree in which every
internal node splits on a literal into two children that add the literal
and its negation, the cubes of the leaves cover. The type `Tree` has no
other trees. -/
theorem split_tree_covers (sig : Signature) (t : Tree) : Covers sig t.cubes :=
  fun _ I _ ρ => cubesFrom_covers I ρ t [] (fun _ h => absurd h List.not_mem_nil)

/-- A set of cubes that does not cover is no cover: the check that the
theorem is about something. The one cube `[⊥]` covers nothing. -/
example (sig : Signature) {D : Type} (I : Interp D) (hm : Models I sig) : ¬ Covers sig [[.fls]] := by
  intro h
  obtain ⟨c, hc, hl⟩ := h D I hm (fun _ => I.tt)
  rw [List.mem_singleton.mp hc] at hl
  exact not_holds_fls hm.tt_ne_ff _ (hl .fls (List.mem_singleton.mpr rfl))

/-! ### Partition composition -/

/-- What the leaf-Result set gives for a tree below the path `path`: for
every leaf, what `compose` takes for the problem of that leaf, which is a
supply of Lemmas and instances over `Γ` and the leaf's cube, and a proof
of false from them. Nothing is assumed of who made the proofs. A Lemma
that depends on a Partition_Assumption is in the supply of every leaf
whose proof uses it, and so inside that leaf's scope (R5.2 criterion 21). -/
inductive Leaves (sig : Signature) (Γ : List Term) : List Term → Tree → Type where
  | leaf {path : List Term} {id : Nat} {Xs : List Term} :
      Supply sig (path ++ Γ) Xs → Proof sig (Xs ++ (path ++ Γ)) .fls → Leaves sig Γ path (.leaf id)
  | split {path : List Term} {l : Term} {pos neg : Tree} :
      Leaves sig Γ (l :: path) pos → Leaves sig Γ (.not l :: path) neg →
      Leaves sig Γ path (.split l pos neg)

/-- Excluded middle: `l ∨ ¬l`, from nothing. -/
def emRule (l : Term) : Rule where
  premises := []
  conclusion := .or l (.not l)

theorem emRule_valid (sig : Signature) (l : Term) : (emRule l).Valid sig := by
  intro D I _ ρ _
  show holds I ρ (.or l (.not l))
  unfold holds
  simp only [eval]
  by_cases h : eval I ρ l = I.tt
  · exact if_pos (Or.inl h)
  · exact if_pos (Or.inr (if_neg h))

/-- Case analysis: from `a ∨ b` and a refutation of each, false. -/
def caseRule (a b : Term) : Rule where
  premises := [.or a b, .imp a .fls, .imp b .fls]
  conclusion := .fls

theorem caseRule_valid (sig : Signature) (a b : Term) : (caseRule a b).Valid sig := by
  intro D I hm ρ hp
  have hor : holds I ρ (.or a b) := hp _ (by simp [caseRule])
  have ha : holds I ρ (.imp a .fls) := hp _ (by simp [caseRule])
  have hb : holds I ρ (.imp b .fls) := hp _ (by simp [caseRule])
  have hcases : holds I ρ a ∨ holds I ρ b := by
    apply Classical.byContradiction
    intro hn
    unfold holds at hor hn
    simp only [eval] at hor
    rw [if_neg hn] at hor
    exact hm.tt_ne_ff hor.symm
  cases hcases with
  | inl h => exact absurd ((holds_imp hm.tt_ne_ff ρ a .fls).mp ha h) (not_holds_fls hm.tt_ne_ff ρ)
  | inr h => exact absurd ((holds_imp hm.tt_ne_ff ρ b .fls).mp hb h) (not_holds_fls hm.tt_ne_ff ρ)

open Classical in
/-- The step of one internal node: one proof of `l ∨ ¬l` by excluded
middle, and the case analysis over the two scopes that discharge `l` and
`¬l` (R5.2 criterion 11). -/
noncomputable def Proof.cases {sig : Signature} {A : List Term} {l : Term}
    (hpos : Proof sig (l :: A) .fls) (hneg : Proof sig (.not l :: A) .fls) : Proof sig A .fls :=
  .step (caseRule l (.not l)) (caseRule_valid sig l (.not l)) fun p hp =>
    if h1 : p = .or l (.not l) then
      h1 ▸ .step (emRule l) (emRule_valid sig l) (fun _ hq => absurd hq List.not_mem_nil)
    else if h2 : p = .imp l .fls then h2 ▸ .scope hpos
    else
      have h3 : p = .imp (.not l) .fls := by
        simp only [caseRule, List.mem_cons, List.not_mem_nil, or_false] at hp
        exact (hp.resolve_left h1).resolve_left h2
      h3 ▸ .scope hneg

/-- `compose_partition`: every leaf is composed as an unpartitioned
problem is (`compose`), in the scope of its Partition_Assumptions; every
internal node joins its two branches by a case analysis on its literal. -/
noncomputable def composePartition {sig : Signature} {Γ : List Term} :
    {path : List Term} → {t : Tree} → Leaves sig Γ path t → Proof sig (path ++ Γ) .fls
  | _, _, .leaf s π => compose s π
  | _, _, .split lp ln => Proof.cases (composePartition lp) (composePartition ln)

/-- Every leaf problem of a leaf-Result set has no model: `compose_sound`
at each leaf. -/
theorem leaves_unsat {sig : Signature} {Γ : List Term} :
    {path : List Term} → {t : Tree} → Leaves sig Γ path t →
      ∀ c, c ∈ t.cubesFrom path → Unsat { sig := sig, assertions := c ++ Γ }
  | path, _, .leaf s π, c, hc => by
    rw [List.mem_singleton.mp hc]
    exact (compose_sound { sig := sig, assertions := path ++ Γ } s π).2
  | _, _, .split lp ln, c, hc => by
    simp only [Tree.cubesFrom] at hc
    cases List.mem_append.mp hc with
    | inl h => exact leaves_unsat lp c h
    | inr h => exact leaves_unsat ln c h

/-- **Partition composition soundness** (P5.2.7). For any problem, any
Partition tree and any leaf proofs that meet the premises of
`compose_sound` for their leaf problems: the composed proof is a
derivation of false whose open assumptions are assertions of the problem,
and the problem has no model.

The second part is shown twice over: it follows from the derivation, and
here it is taken from `compose_sound` at the leaves, `split_tree_covers`
and the cover argument of `partition_sound`, as P5.2.7 names them. -/
theorem compose_partition_sound (p : Problem) (t : Tree) (lv : Leaves p.sig p.assertions [] t) :
    Derives p.sig p.assertions .fls ∧ Unsat p :=
  ⟨(composePartition lv).derives,
   partition_unsat p t.cubes (split_tree_covers p.sig t) (leaves_unsat lv)⟩

/-- The same from the derivation alone. -/
theorem compose_partition_derives_unsat (p : Problem) (t : Tree) (lv : Leaves p.sig p.assertions [] t) :
    Unsat p :=
  derives_false_unsat p p.assertions (fun _ h => h) (composePartition lv).derives

/-- A check that the theorem is about something: `p ∨ q` is refuted by a
split on `p`, where the leaf of `¬p` supplies the Lemma `q`. -/
example (sig : Signature) (a b : Term) :
    Unsat { sig, assertions := [.imp a .fls, .imp (.not a) b, .imp b .fls] } :=
  (compose_partition_sound { sig, assertions := [.imp a .fls, .imp (.not a) b, .imp b .fls] }
    (.split a (.leaf 0) (.leaf 1))
    (.split
      (.leaf .none (.modusPonens (a := a) (.assume (by simp)) (.assume (by simp))))
      (.leaf (Xs := [b])
        (.lemma .none (.modusPonens (a := .not a) (.assume (by simp)) (.assume (by simp))))
        (.modusPonens (a := b) (.assume (by simp)) (.assume (by simp)))))).2

/-! ### The trace model with Partitions

The trace model of `DP/Trace.lean`, with three more events: the Scheduler
records a Partition tree for a Goal, a Partition Result arrives, and the
checker has run on the Composed_Certificate of a leaf-Result set. A
Partition Result records no Verdict by itself (R3.5 criterion 2). A
leaf-Result set gives its Goal a label only where the Goal has a recorded
tree and every leaf of it has an accepted Result that reports a proof
(R5.2 criterion 12), and then the label is the one that the checker run
gives against the local print of the whole Goal.
-/

variable {W : World} {S : Session W}

/-- The problem of a Partition: the local print with the cube. -/
def leafProblem (S : Session W) (g : S.Goal) (cube : List Term) : W.Problem :=
  { sig := (S.printLocal g).sig, assertions := cube ++ (S.printLocal g).assertions }

inductive PEvent (W : World) (S : Session W) where
  /-- An event of a Session without partitioning. -/
  | base (e : Event W S)
  /-- The Scheduler records a Partition tree of the Goal. -/
  | tree (g : S.Goal) (t : Tree)
  /-- A Result of a Partition Job arrives: which Partition it names, and
  what else it says. -/
  | leafResult (g : S.Goal) (leaf : Nat) (r : ResultEvent W)
  /-- The checker ran on the Composed_Certificate of the leaf-Result set
  of the Goal. -/
  | leafSet (g : S.Goal) (c : CheckEvent W)

structure PState (S : Session W) where
  base : State S
  /-- The recorded tree of a Goal: the first one stays. -/
  trees : S.Goal → Option Tree
  /-- The Partitions of a Goal with an accepted Result that reports a proof. -/
  proved : S.Goal → List Nat

/-- R3.5 criteria 4 and 5: a Partition Result is accepted when it names a
Partition of the recorded tree, its Task_Hash is that of the local print
with the Partition_Assumptions of that Partition, the print is one task,
and, from the Cluster, it is authentic. -/
def acceptedLeaf (S : Session W) (t : Tree) (g : S.Goal) (leaf : Nat) (r : ResultEvent W) : Bool :=
  match t.cubeFrom [] leaf with
  | none => false
  | some cube =>
    S.hashEq r.taskHash (W.hash (leafProblem S g cube)) && S.oneTask g &&
      (match r.remote with | none => true | some f => authentic f)

/-- Every leaf of the tree has an accepted Result that reports a proof. -/
def covered (t : Tree) (proved : List Nat) : Bool := t.leaves.all (fun id => proved.contains id)

def pstep (S : Session W) (st : PState S) : PEvent W S → PState S
  | .base e => { st with base := step S st.base e }
  | .tree g t =>
    match st.trees g with
    | some _ => st
    | none => { st with trees := fun g' => if S.decGoal g' g |>.decide then some t else st.trees g' }
  | .leafResult g leaf r =>
    match st.trees g with
    | none => st
    | some t =>
      if acceptedLeaf S t g leaf r && r.answer == Answer.valid then
        { st with proved := fun g' => if S.decGoal g' g |>.decide then leaf :: st.proved g' else st.proved g' }
      else st
  | .leafSet g c =>
    match st.trees g with
    | none => st
    | some t =>
      if covered t (st.proved g) then { st with base := stepCheck S st.base g c }
      -- Incomplete cover: unchecked, whatever the checker said.
      else { st with base := lose S st.base g .unchecked }

def prun (S : Session W) (trace : List (PEvent W S)) : PState S :=
  trace.foldl (pstep S) { base := { verdicts := fun _ => none, lost := fun _ => [] },
                          trees := fun _ => none, proved := fun _ => [] }

/-- The checker runs of a trace, as events of the model without
partitioning: `CheckerSound` speaks of these. The run on a
Composed_Certificate is a checker run as every other. -/
def checks : List (PEvent W S) → List (Event W S)
  | [] => []
  | .base e :: es => e :: checks es
  | .leafSet g c :: es => .check g c :: checks es
  | _ :: es => checks es

theorem base_mem_checks : ∀ (trace : List (PEvent W S)) (e : Event W S),
    PEvent.base e ∈ trace → e ∈ checks trace
  | [], _, h => absurd h List.not_mem_nil
  | x :: es, e, h => by
    cases h with
    | head => exact List.mem_cons_self ..
    | tail _ h =>
      have ih := base_mem_checks es e h
      cases x with
      | base e' => exact List.mem_cons_of_mem _ ih
      | tree _ _ => exact ih
      | leafResult _ _ _ => exact ih
      | leafSet _ _ => exact List.mem_cons_of_mem _ ih

theorem leafSet_mem_checks : ∀ (trace : List (PEvent W S)) (g : S.Goal) (c : CheckEvent W),
    PEvent.leafSet g c ∈ trace → Event.check g c ∈ checks trace
  | [], _, _, h => absurd h List.not_mem_nil
  | x :: es, g, c, h => by
    cases h with
    | head => exact List.mem_cons_self ..
    | tail _ h =>
      have ih := leafSet_mem_checks es g c h
      cases x with
      | base e' => exact List.mem_cons_of_mem _ ih
      | tree _ _ => exact ih
      | leafResult _ _ _ => exact ih
      | leafSet _ _ => exact List.mem_cons_of_mem _ ih

/-- A step keeps the invariant of `DP/Verdict.lean`, where the proof labels
that the event gives are justified. -/
theorem pstep_justified (P : Label → Prop) (hP : ∀ o, ¬ P (.nonProof o)) (st : PState S)
    (e : PEvent W S)
    (hres : ∀ e', e = PEvent.base e' → ∀ g r l, delivers e' = some (g, r) →
      resultLabel S g r = some l → P l → W.Unsat (S.printLocal g))
    (hchk : ∀ g c l, (e = PEvent.base (.check g c) ∨ e = PEvent.leafSet g c) →
      checkLabel S g c = some l → P l → W.Unsat (S.printLocal g))
    (hv : Justified P S st.base.verdicts) : Justified P S (pstep S st e).base.verdicts := by
  cases e with
  | base e' =>
    exact step_justified P hP st.base e' (hres e' rfl)
      (fun g c l heq => hchk g c l (Or.inl (heq ▸ rfl))) hv
  | tree g t =>
    simp only [pstep]
    split <;> exact hv
  | leafResult g leaf r =>
    simp only [pstep]
    split
    · exact hv
    · split <;> exact hv
  | leafSet g c =>
    simp only [pstep]
    split
    · exact hv
    · split
      · exact stepCheck_justified P st.base g c (fun l => hchk g c l (Or.inr rfl)) hv
      · exact hv

theorem pfoldl_justified (P : Label → Prop) (hP : ∀ o, ¬ P (.nonProof o)) (trace : List (PEvent W S))
    (hres : ∀ e, PEvent.base e ∈ trace → ∀ g r l, delivers e = some (g, r) →
      resultLabel S g r = some l → P l → W.Unsat (S.printLocal g))
    (hchk : ∀ g c l, (PEvent.base (.check g c) ∈ trace ∨ PEvent.leafSet g c ∈ trace) →
      checkLabel S g c = some l → P l → W.Unsat (S.printLocal g)) :
    ∀ (es : List (PEvent W S)) (st : PState S), (∀ e, e ∈ es → e ∈ trace) →
      Justified P S st.base.verdicts → Justified P S (es.foldl (pstep S) st).base.verdicts := by
  intro es
  induction es with
  | nil => intro st _ hv; exact hv
  | cons e es ih =>
    intro st hsub hv
    have he : e ∈ trace := hsub e (List.mem_cons_self ..)
    refine ih _ (fun e' h => hsub e' (List.mem_cons_of_mem _ h)) (pstep_justified P hP st e ?_ ?_ hv)
    · intro e' heq
      exact hres e' (heq ▸ he)
    · intro g c l hor
      refine hchk g c l ?_
      cases hor with
      | inl h => exact Or.inl (h ▸ he)
      | inr h => exact Or.inr (h ▸ he)

/-- **Partitioned verdict soundness** (P3.5.9). In the trace model with
Partition Jobs, recorded Partition trees and leaf-Result sets, under
`CheckerSound` and `NoCollision`: every certified Verdict of a Goal,
recorded from a leaf-Result set or from the certificate of one Result,
has unsatisfiable assertions in the Goal's local print. Nothing is assumed
of the solvers, the Workers, the trees or the leaf Results. -/
theorem verdict_sound_partition (trace : List (PEvent W S)) (hN : NoCollision W)
    (hC : CheckerSound (checks trace)) (g : S.Goal)
    (h : (prun S trace).base.verdicts g = some Label.certified) : W.Unsat (S.printLocal g) := by
  refine pfoldl_justified (fun l => l = Label.certified) (fun o hp => by cases hp) trace ?_ ?_ trace _
    (fun _ h => h) (fun _ _ h => by cases h) g _ h rfl
  · intro e _ g r l _ hlab hcert
    unfold resultLabel at hlab
    split at hlab
    · cases hlab; cases hcert
    · cases hlab
  · intro g c l hor hlab _
    refine check_unsat (checks trace) hN hC g c l ?_ hlab
    cases hor with
    | inl h => exact base_mem_checks trace _ h
    | inr h => exact leafSet_mem_checks trace g c h

/-- The events of a Session without partitioning among the events of a
trace: `WorkerHonest` speaks of the Results that these deliver. -/
def baseEvents : List (PEvent W S) → List (Event W S)
  | [] => []
  | .base e :: es => e :: baseEvents es
  | _ :: es => baseEvents es

theorem base_mem_baseEvents : ∀ (trace : List (PEvent W S)) (e : Event W S),
    PEvent.base e ∈ trace → e ∈ baseEvents trace
  | [], _, h => absurd h List.not_mem_nil
  | x :: es, e, h => by
    cases h with
    | head => exact List.mem_cons_self ..
    | tail _ h =>
      have ih := base_mem_baseEvents es e h
      cases x with
      | base e' => exact List.mem_cons_of_mem _ ih
      | tree _ _ => exact ih
      | leafResult _ _ _ => exact ih
      | leafSet _ _ => exact ih

/-- Property 2 for a Session with Partitions: every proof label of the
extended trace model is justified under the four hypotheses of
`verdict_sound`. A Partition Result is no premise: `WorkerHonest` is asked
of the whole-Goal Results alone. -/
theorem verdict_sound_partitioned (trace : List (PEvent W S)) (hS : SolverSound S)
    (hW : WorkerHonest (baseEvents trace)) (hN : NoCollision W) (hC : CheckerSound (checks trace))
    (g : S.Goal) (l : Label) (h : (prun S trace).base.verdicts g = some l) (hl : l.isProof = true) :
    W.Unsat (S.printLocal g) := by
  refine pfoldl_justified (fun l => l.isProof = true) (fun o hp => by cases hp) trace ?_ ?_ trace _
    (fun _ h => h) (fun _ _ h => by cases h) g l h hl
  · intro e he g r l hd hlab _
    obtain ⟨hans, hunp, hhash, hauth⟩ := standalone_facts g r l hlab
    obtain ⟨p, hp, hproves⟩ := hW e (base_mem_baseEvents trace e he) g r hd hauth hans
    have : p = S.printLocal g := hN _ _ (hp.trans hhash)
    exact this ▸ hS _ _ hunp hproves
  · intro g c l hor hlab _
    refine check_unsat (checks trace) hN hC g c l ?_ hlab
    cases hor with
    | inl h => exact base_mem_checks trace _ h
    | inr h => exact leafSet_mem_checks trace g c h

/-- A single Partition Result records no Verdict and no outcome: it never
wins its Race (R3.5 criterion 2, P3.5.5). -/
theorem leafResult_no_verdict (st : PState S) (g : S.Goal) (leaf : Nat) (r : ResultEvent W) :
    (pstep S st (.leafResult g leaf r)).base = st.base := by
  simp only [pstep]
  split
  · rfl
  · split <;> rfl

/-- A leaf-Result set gives its Goal a Verdict only with a recorded tree
whose every leaf has an accepted Result that reports a proof, and then
only the label of the checker run (R5.2 criterion 12: no Verdict from an
incomplete cover). -/
theorem leafSet_needs_cover (st : PState S) (g g' : S.Goal) (c : CheckEvent W) (l : Label)
    (h0 : st.base.verdicts g' = none)
    (h : (pstep S st (.leafSet g c)).base.verdicts g' = some l) :
    g' = g ∧ (∃ t, st.trees g = some t ∧ covered t (st.proved g) = true) ∧ checkLabel S g c = some l := by
  simp only [pstep] at h
  split at h
  · rw [h0] at h; cases h
  · rename_i t ht
    split at h
    · rename_i hcov
      have hc : (stepCheck S st.base g c).verdicts g' = some l := h
      unfold stepCheck at hc
      split at hc
      · rename_i l' hl'
        simp only [recordIn, record, h0] at hc
        by_cases hgg : g' = g
        · simp [hgg] at hc
          exact ⟨hgg, ⟨t, ht, hcov⟩, hc ▸ hl'⟩
        · simp [hgg] at hc
      · split at hc
        · rw [show (lose S st.base g _).verdicts g' = st.base.verdicts g' from rfl, h0] at hc
          cases hc
        · rw [h0] at hc
          cases hc
    · rw [show (lose S st.base g Outcome.unchecked).verdicts g' = st.base.verdicts g' from rfl, h0] at h
      cases h

/-- A Partition Result counts for its leaf only with the Task_Hash of the
local print with the Partition_Assumptions of the Partition that it
names: with `NoCollision`, the problem that the Worker's solver ran on is
that leaf problem (R3.5 criterion 4, P3.5.3). -/
theorem acceptedLeaf_bound (hN : NoCollision W) (t : Tree) (g : S.Goal) (leaf : Nat) (r : ResultEvent W)
    (h : acceptedLeaf S t g leaf r = true) (p : W.Problem) (hp : W.hash p = r.taskHash) :
    ∃ cube, t.cubeFrom [] leaf = some cube ∧ p = leafProblem S g cube := by
  unfold acceptedLeaf at h
  cases hc : t.cubeFrom [] leaf with
  | none => rw [hc] at h; cases h
  | some cube =>
    rw [hc] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨cube, rfl, hN _ _ (hp.trans ((S.hashEq_iff _ _).mp h.1.1))⟩

end DP

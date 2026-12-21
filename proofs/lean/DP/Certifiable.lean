/-
Certifiability (R7.1, P7.1.8): when the import list of a Result passed
re-admission against its target problem and its Lemmas follow from what
their Provenance_Records name, the target problem entails every element of
the extended problem, and the composed certificate has open assumptions of
the target problem alone. So the certificates that the System composes can
be accepted. This is not a premise of `verdict_sound`, which does not
depend on this file.

The sharing stages are not there yet, so the theorem has their theorems as
hypotheses. Re-admission is the parameter `Readmitted`, and the two
hypotheses say of it what `admission_sound` and `admission_sound_seq`
(R3.4), with `canon_injective` and `cross_goal_sound` (R4.1, R4.2) for a
Lemma of another Goal, and `hint_sound` (R4.4) will prove of the pass that
`readmit` runs. Tasks 26.1, 31.1 and 33.1 discharge them. `Pass`, below, is
a pass for which both hold, so they do not contradict each other.
-/
import DP.Compose

namespace DP

/-- An element of an import list. -/
inductive Import where
  /-- A Lemma with the assertions that its Dependency_Set names and the
  texts of its used Lemmas and hints. -/
  | lemma (text : Term) (deps used : List Term)
  /-- An Instantiation_Hint with the instance that `instantiate` recomputes
  from the target problem. -/
  | hint (quantified inst : Term)

/-- The Lemma text, or the recomputed instance. -/
def Import.text : Import → Term
  | .lemma t _ _ => t
  | .hint _ t => t

/-- What the Provenance_Record of a Lemma claims: its Dependency_Set and
its used Lemmas entail it. Nothing is claimed of a hint. -/
def Import.Holds (sig : Signature) : Import → Prop
  | .lemma t deps used => Entails sig (deps ++ used) t
  | .hint _ _ => True

/-- The assertions of the extended problem (R5.1): those of the target
problem and the texts of the imports. -/
def extended (p : Problem) (imports : List Import) : List Term :=
  imports.map Import.text ++ p.assertions

/-- `admission_sound` and `admission_sound_seq`, for one pass: a Lemma that
was admitted, after the elements that were admitted before it, is entailed
by the target problem. -/
def AdmissionSound (Readmitted : Problem → List Import → Prop) : Prop :=
  ∀ p imports, Readmitted p imports → (∀ e, e ∈ imports → e.Holds p.sig) →
    ∀ t deps used, Import.lemma t deps used ∈ imports → Entails p.sig p.assertions t

/-- `hint_sound`: the instance of an admitted hint is entailed by the
target problem. -/
def HintSound (Readmitted : Problem → List Import → Prop) : Prop :=
  ∀ p imports, Readmitted p imports →
    ∀ h t, Import.hint h t ∈ imports → Entails p.sig p.assertions t

/-- P7.1.8. `p` is the target problem, the assertions of the Goal_Version
with the Partition_Assumptions of the Result's Partition. `imports` passed
re-admission, and what the provenance of its Lemmas claims holds.
`compose_plan` gave an order, in which the proofs supply `Xs`, and the
target proof uses the assertions and `Xs`.

With `imports` the import closure of the Result, the first part speaks of
its whole extended problem. A Lemma whose provenance claims something false
is no member of it that the first part covers; with `imports` the
certification obligation, it speaks of what the target proof uses. -/
theorem certifiable (Readmitted : Problem → List Import → Prop)
    (admission_sound : AdmissionSound Readmitted) (hint_sound : HintSound Readmitted)
    (p : Problem) (imports : List Import) (hadmitted : Readmitted p imports)
    (hprovenance : ∀ e, e ∈ imports → e.Holds p.sig)
    {Xs : List Term} (plan : Supply p.sig p.assertions Xs) (target : Proof p.sig (Xs ++ p.assertions) .fls) :
    (∀ X, X ∈ extended p imports → Entails p.sig p.assertions X) ∧ Derives p.sig p.assertions .fls := by
  refine ⟨?_, (compose_sound p plan target).1⟩
  intro X hX
  rcases List.mem_append.mp hX with hX | hX
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hX
    cases e with
    | lemma t deps used => exact admission_sound p imports hadmitted hprovenance t deps used he
    | hint h t => exact hint_sound p imports hadmitted h t he
  · exact fun _ _ _ _ hA => hA X hX

/-! ### The hypotheses can hold -/

/-- A re-admission pass over imports, the latest first: the Dependency_Set
of a Lemma is in the target problem and its used Lemmas were admitted
before it; a hint is of an assertion of the target problem. -/
inductive Pass (p : Problem) : List Import → Prop where
  | nil : Pass p []
  | lemma {imports : List Import} {t : Term} {deps used : List Term} : Pass p imports →
      (∀ a, a ∈ deps → a ∈ p.assertions) → (∀ a, a ∈ used → a ∈ imports.map Import.text) →
      Pass p (.lemma t deps used :: imports)
  | hint {imports : List Import} {h t : Term} : Pass p imports → h ∈ p.assertions → Instance p.sig h t →
      Pass p (.hint h t :: imports)

theorem pass_sound (p : Problem) (imports : List Import) (hpass : Pass p imports)
    (hprovenance : ∀ e, e ∈ imports → e.Holds p.sig) :
    ∀ e, e ∈ imports → Entails p.sig p.assertions e.text := by
  induction hpass with
  | nil => exact fun _ he => absurd he List.not_mem_nil
  | @lemma imports t deps used _ hdeps hused ih =>
    have before := ih (fun e he => hprovenance e (.tail _ he))
    intro e he
    cases he with
    | tail _ he => exact before e he
    | head =>
      intro D I hm ρ hA
      refine hprovenance (.lemma t deps used) (.head _) D I hm ρ ?_
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hA a (hdeps a ha)
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hused a ha)
        exact before e he D I hm ρ hA
  | @hint imports h t _ hin hi ih =>
    have before := ih (fun e he => hprovenance e (.tail _ he))
    intro e he
    cases he with
    | tail _ he => exact before e he
    | head => exact (Proof.instantiate hi (.assume hin)).sound

/-- Where the provenance of every Lemma holds, the hypotheses of
`certifiable` hold of this pass. -/
theorem pass_meets_the_hypotheses :
    AdmissionSound Pass ∧ HintSound (fun p imports => Pass p imports ∧ ∀ e, e ∈ imports → e.Holds p.sig) :=
  ⟨fun p imports hr hp t deps used he => pass_sound p imports hr hp (.lemma t deps used) he,
    fun p imports hr h t he => pass_sound p imports hr.1 hr.2 (.hint h t) he⟩

end DP

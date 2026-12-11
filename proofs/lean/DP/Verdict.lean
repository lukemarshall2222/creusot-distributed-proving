/-
`verdict_sound` (P7.1.2): in the trace model, a Goal with a proof label
has unsatisfiable assertions, under four named hypotheses and nothing
else.

- proved-standalone: from `SolverSound`, `WorkerHonest` and `NoCollision`.
- certified: from `CheckerSound` and `NoCollision` alone.

The traces have Results, checker runs, Result_Cache hits and the ends of
Races, in any order and any number. Beside the two theorems the file
shows what the trace model says of the Race and of the cache: a recorded
Verdict never changes (late Results), a Race that ends without a winner
gives no proof label, a valid cache entry is labelled as the Result that
it stores, and `mostInformative` is the least outcome of its list.

That a certificate which refutes a problem shows it unsatisfiable is a
theorem of `DP/Model.lean`, not a hypothesis.
-/
import DP.Trace

namespace DP

variable {W : World} {S : Session W}

/-- NG-3, TB-12: an Unpatched_Solver of the Lock_File that reports a proof
of a problem is right. -/
def SolverSound (S : Session W) : Prop :=
  ∀ s p, S.unpatched s = true → W.Proves s p → W.Unsat p

/-- NG-7, TB-2: what a Result reports is what happened. For every Result
that the trace hands to the Verdict_Recorder, received or stored in a
Result_Cache entry that passes its validation, that is authentic (or is of
a run that the Front_End started itself) and reports a proof, the solver
that it names ran on a problem with the Task_Hash that it names, and
reported a proof of it. For a stored Result this includes that the store
gave back what was written (TB-10). -/
def WorkerHonest (trace : List (Event W S)) : Prop :=
  ∀ e, e ∈ trace → ∀ g r, delivers e = some (g, r) →
    (match r.remote with | none => True | some f => authentic f = true) →
    r.answer = Answer.valid →
    ∃ p, W.hash p = r.taskHash ∧ W.Proves r.solver p

/-- TB-1: the hash function is injective on the problems whose hashes the
trace compares. -/
def NoCollision (W : World) : Prop :=
  ∀ p q : W.Problem, W.hash p = W.hash q → p = q

/-- TB-3, TB-4, TB-11: for every checker run of the trace by the pinned
checker with the pinned signature files that reports accept, the
certificate is a derivation of false from assertions of the reference
file that the checker was given. -/
def CheckerSound (trace : List (Event W S)) : Prop :=
  ∀ g c, Event.check g c ∈ trace →
    c.checkerPinned = true → c.signaturePinned = true → c.accepted = true →
    ∃ p, W.hash p = c.referenceHash ∧ W.Refutes c.cert p

/-- A Result that gives proved-standalone is of an Unpatched_Solver, bound
to the local print, accepted, and reports a proof. -/
theorem standalone_facts (g : S.Goal) (r : ResultEvent W) (l : Label)
    (h0 : resultLabel S g r = some l) :
    r.answer = Answer.valid ∧ S.unpatched r.solver = true ∧
    r.taskHash = W.hash (S.printLocal g) ∧
    (match r.remote with | none => True | some f => authentic f = true) := by
  have h : (accepted S g r && label (resultFacts S g r) == Label.provedStandalone) = true := by
    unfold resultLabel at h0
    split at h0
    · assumption
    · cases h0
  have hacc : accepted S g r = true := by
    cases ha : accepted S g r <;> simp [ha] at h ⊢
  have hlab : label (resultFacts S g r) = Label.provedStandalone := by
    cases ha : accepted S g r <;> simp [ha] at h
    exact h
  -- The label is proved-standalone only through `standalone`.
  have hst : standalone (resultFacts S g r) = true := by
    unfold label at hlab
    cases hc : classify (resultFacts S g r).answer (lemmaDependent (resultFacts S g r)) with
    | some o => rw [hc] at hlab; cases hlab
    | none =>
      rw [hc] at hlab
      cases hs : standalone (resultFacts S g r) with
      | true => rfl
      | false => simp [hs] at hlab
  simp only [standalone, bound, lemmaDependent, resultFacts, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, beq_iff_eq, Bool.not_eq_false'] at hst
  obtain ⟨⟨⟨⟨_, hans⟩, hhash, _⟩, _⟩, ⟨⟨⟨_, _⟩, _⟩, hunp⟩, _⟩ := hst
  refine ⟨hans, hunp, (S.hashEq_iff _ _).mp hhash, ?_⟩
  unfold accepted at hacc
  cases hr : r.remote with
  | none => trivial
  | some f =>
    rw [hr] at hacc
    simp only [acceptRemote, Bool.and_eq_true] at hacc
    exact hacc.1

/-- A checker run that gives certified is of the pinned checker with the
pinned signature files, accepted, on a reference with the hash of the
local print. -/
theorem certified_facts (g : S.Goal) (c : CheckEvent W) (l : Label)
    (h0 : checkLabel S g c = some l) :
    c.checkerPinned = true ∧ c.signaturePinned = true ∧ c.accepted = true ∧
    c.referenceHash = W.hash (S.printLocal g) := by
  have h : (labelFromChecker (checkFacts S g c) == Label.certified) = true := by
    unfold checkLabel at h0
    split at h0
    · assumption
    · cases h0
  have hl : labelFromChecker (checkFacts S g c) = Label.certified := by simpa using h
  unfold labelFromChecker at hl
  simp only [checkFacts] at hl
  split at hl
  · rename_i hall
    simp only [Bool.and_eq_true] at hall
    obtain ⟨⟨⟨⟨⟨⟨_, hp⟩, hs⟩, hb, _⟩, ha⟩, _⟩, _⟩ := hall
    exact ⟨hp, hs, ha, (S.hashEq_iff _ _).mp hb⟩
  · split at hl <;> cases hl

/-! ### The invariant -/

/-- The Verdicts whose label has property `P` are justified: the
assertions of their Goals are unsatisfiable. -/
def Justified (P : Label → Prop) (S : Session W) (v : Verdicts S) : Prop :=
  ∀ g l, v g = some l → P l → W.Unsat (S.printLocal g)

theorem record_justified (P : Label → Prop) (v : Verdicts S) (g : S.Goal) (l : Label)
    (hv : Justified P S v) (hg : P l → W.Unsat (S.printLocal g)) :
    Justified P S (record S v g l) := by
  intro g' l' h hp
  unfold record at h
  cases hold : v g' with
  | some old =>
    rw [hold] at h
    cases h
    exact hv g' _ hold hp
  | none =>
    rw [hold] at h
    by_cases hgg : g' = g
    · simp [hgg] at h
      rw [hgg]; exact hg (h ▸ hp)
    · simp [hgg] at h

theorem stepResult_justified (P : Label → Prop) (hP : ∀ o, ¬ P (.nonProof o)) (st : State S)
    (g : S.Goal) (r : ResultEvent W)
    (h : ∀ l, resultLabel S g r = some l → P l → W.Unsat (S.printLocal g))
    (hv : Justified P S st.verdicts) : Justified P S (stepResult S st g r).verdicts := by
  unfold stepResult
  split
  · rename_i l hl
    exact record_justified P st.verdicts g l hv (h l hl)
  · split
    · split
      · exact record_justified P st.verdicts g _ hv (fun hp => absurd hp (hP _))
      · exact hv
    · exact hv

theorem stepCheck_justified (P : Label → Prop) (st : State S) (g : S.Goal) (c : CheckEvent W)
    (h : ∀ l, checkLabel S g c = some l → P l → W.Unsat (S.printLocal g))
    (hv : Justified P S st.verdicts) : Justified P S (stepCheck S st g c).verdicts := by
  unfold stepCheck
  split
  · rename_i l hl
    exact record_justified P st.verdicts g l hv (h l hl)
  · split
    · exact hv
    · exact hv

/-- Each step keeps the invariant, where the proof labels that the event
gives are justified. -/
theorem step_justified (P : Label → Prop) (hP : ∀ o, ¬ P (.nonProof o)) (st : State S)
    (e : Event W S)
    (hres : ∀ g r l, delivers e = some (g, r) → resultLabel S g r = some l → P l →
      W.Unsat (S.printLocal g))
    (hchk : ∀ g c l, e = Event.check g c → checkLabel S g c = some l → P l →
      W.Unsat (S.printLocal g))
    (hv : Justified P S st.verdicts) : Justified P S (step S st e).verdicts := by
  cases e with
  | result g r => exact stepResult_justified P hP st g r (fun l => hres g r l rfl) hv
  | check g c => exact stepCheck_justified P st g c (fun l => hchk g c l rfl) hv
  | cacheHit g c =>
    simp only [step]
    split
    · rename_i hval
      exact stepResult_justified P hP st g c.result
        (fun l => hres g c.result l (by simp [delivers, hval])) hv
    · exact hv
  | raceEnd g => exact record_justified P st.verdicts g _ hv (fun hp => absurd hp (hP _))

theorem foldl_justified (P : Label → Prop) (hP : ∀ o, ¬ P (.nonProof o)) (trace : List (Event W S))
    (hres : ∀ e, e ∈ trace → ∀ g r l, delivers e = some (g, r) → resultLabel S g r = some l →
      P l → W.Unsat (S.printLocal g))
    (hchk : ∀ g c l, Event.check g c ∈ trace → checkLabel S g c = some l → P l →
      W.Unsat (S.printLocal g)) :
    ∀ (es : List (Event W S)) (st : State S), (∀ e, e ∈ es → e ∈ trace) →
      Justified P S st.verdicts → Justified P S (es.foldl (step S) st).verdicts := by
  intro es
  induction es with
  | nil => intro st _ hv; exact hv
  | cons e es ih =>
    intro st hsub hv
    have he : e ∈ trace := hsub e (List.mem_cons_self ..)
    exact ih _ (fun e' h => hsub e' (List.mem_cons_of_mem _ h))
      (step_justified P hP st e (hres e he) (fun g c l heq => hchk g c l (heq ▸ he)) hv)

/-- A checker run of the trace that certifies its Goal shows that the
Goal's assertions are unsatisfiable: from `CheckerSound` and `NoCollision`. -/
theorem check_unsat (trace : List (Event W S)) (hN : NoCollision W) (hC : CheckerSound trace)
    (g : S.Goal) (c : CheckEvent W) (l : Label) (he : Event.check g c ∈ trace)
    (h : checkLabel S g c = some l) : W.Unsat (S.printLocal g) := by
  obtain ⟨hp, hs, ha, hhash⟩ := certified_facts g c l h
  obtain ⟨p, hph, href⟩ := hC g c he hp hs ha
  have : p = S.printLocal g := hN _ _ (hph.trans hhash)
  exact this ▸ W.refutes_unsat _ _ href

/-- **Verdict soundness** (P7.1.2). For every trace of a Session and every
proof label that it records: the assertions of the Goal's local print are
unsatisfiable. -/
theorem verdict_sound (trace : List (Event W S)) (hS : SolverSound S)
    (hW : WorkerHonest trace) (hN : NoCollision W) (hC : CheckerSound trace)
    (g : S.Goal) (l : Label) (h : (run S trace).verdicts g = some l) (hl : l.isProof = true) :
    W.Unsat (S.printLocal g) := by
  refine foldl_justified (fun l => l.isProof = true) (fun o hp => by cases hp) trace ?_ ?_ trace _
    (fun _ h => h) (fun _ _ h => by cases h) g l h hl
  · intro e he g r l hd hlab _
    obtain ⟨hans, hunp, hhash, hauth⟩ := standalone_facts g r l hlab
    obtain ⟨p, hp, hproves⟩ := hW e he g r hd hauth hans
    have : p = S.printLocal g := hN _ _ (hp.trans hhash)
    exact this ▸ hS _ _ hunp hproves
  · intro g c l he hlab _
    exact check_unsat trace hN hC g c l he hlab

/-- The Verdict of a Goal at the end of a Session, where it is a proof
label, is justified: `finalLabel` gives a proof label only from a
recorded Verdict. -/
theorem final_label_sound (trace : List (Event W S)) (hS : SolverSound S)
    (hW : WorkerHonest trace) (hN : NoCollision W) (hC : CheckerSound trace)
    (g : S.Goal) (hl : (finalLabel S (run S trace) g).isProof = true) :
    W.Unsat (S.printLocal g) := by
  unfold finalLabel at hl
  cases hv : (run S trace).verdicts g with
  | some l =>
    rw [hv] at hl
    exact verdict_sound trace hS hW hN hC g l hv hl
  | none =>
    rw [hv] at hl
    cases hl

/-! ### The certified route alone

Part (b) of P7.1.2: a certified Verdict is justified from `CheckerSound`
and `NoCollision`, whatever the solvers, the Workers and the Result_Cache
of the trace did.
-/

theorem certified_sound (trace : List (Event W S)) (hN : NoCollision W) (hC : CheckerSound trace)
    (g : S.Goal) (h : (run S trace).verdicts g = some Label.certified) :
    W.Unsat (S.printLocal g) := by
  refine foldl_justified (fun l => l = Label.certified) (fun o hp => by cases hp) trace ?_ ?_ trace _
    (fun _ h => h) (fun _ _ h => by cases h) g _ h rfl
  · intro e _ g r l _ hlab hcert
    unfold resultLabel at hlab
    split at hlab
    · cases hlab; cases hcert
    · cases hlab
  · intro g c l he hlab _
    exact check_unsat trace hN hC g c l he hlab

/-! ### The Race

A Verdict, once recorded, stays: a Result that comes after it, of a Job
that lost the Race or of the Result_Cache, changes nothing. A Race that
ends without a winner gives the most informative outcome of its Jobs,
which is never a proof label.
-/

theorem record_stable (v : Verdicts S) (g g' : S.Goal) (l l' : Label) (h : v g = some l) :
    record S v g' l' g = some l := by
  simp [record, h]

theorem step_stable (st : State S) (e : Event W S) (g : S.Goal) (l : Label)
    (h : st.verdicts g = some l) : (step S st e).verdicts g = some l := by
  have hrec : ∀ g' l', (recordIn S st g' l').verdicts g = some l :=
    fun g' l' => record_stable st.verdicts g g' l l' h
  have hres : ∀ g' r, (stepResult S st g' r).verdicts g = some l := by
    intro g' r
    unfold stepResult
    split
    · exact hrec _ _
    · split
      · split
        · exact record_stable st.verdicts g g' l _ h
        · exact h
      · exact h
  cases e with
  | result g' r => exact hres g' r
  | check g' c =>
    show (stepCheck S st g' c).verdicts g = some l
    unfold stepCheck
    split
    · exact hrec _ _
    · split
      · exact h
      · exact h
  | cacheHit g' c =>
    simp only [step]
    split
    · exact hres g' c.result
    · exact h
  | raceEnd g' => exact hrec _ _

theorem foldl_stable (g : S.Goal) (l : Label) : ∀ (es : List (Event W S)) (st : State S),
    st.verdicts g = some l → (es.foldl (step S) st).verdicts g = some l := by
  intro es
  induction es with
  | nil => intro st h; exact h
  | cons e es ih => intro st h; exact ih _ (step_stable st e g l h)

/-- **Late Results.** The Verdict that a trace records for a Goal is its
Verdict after every continuation of the trace. -/
theorem verdict_stable (trace later : List (Event W S)) (g : S.Goal) (l : Label)
    (h : (run S trace).verdicts g = some l) : (run S (trace ++ later)).verdicts g = some l := by
  unfold run
  rw [List.foldl_append]
  exact foldl_stable g l later _ h

/-- The end of a Race of a Goal without a Verdict records the most
informative outcome of its Jobs: not a proof label. -/
theorem endRace_records (st : State S) (g : S.Goal) (h : st.verdicts g = none) :
    (endRace S st g).verdicts g = some (.nonProof (mostInformative (st.lost g))) := by
  simp [endRace, recordIn, record, h]

/-- The end of a Race changes the Verdict of no other Goal. -/
theorem endRace_other (st : State S) (g g' : S.Goal) (h : g' ≠ g) :
    (endRace S st g).verdicts g' = st.verdicts g' := by
  simp only [endRace, recordIn, record]
  cases st.verdicts g' with
  | some old => rfl
  | none => simp [h]

/-- A proof label is recorded only by a Result or a checker run that
gives it: if a step gives a Goal without a Verdict a proof label, the
event is a Result, received or from the Result_Cache, or a checker run. -/
theorem proof_label_from_evidence (st : State S) (e : Event W S) (g : S.Goal) (l : Label)
    (h0 : st.verdicts g = none) (h : (step S st e).verdicts g = some l) (hl : l.isProof = true) :
    (∃ r, delivers e = some (g, r) ∧ resultLabel S g r = some l) ∨
    (∃ c, e = Event.check g c ∧ checkLabel S g c = some l) := by
  have hrec : ∀ g' l', (record S st.verdicts g' l') g = some l → g = g' ∧ l' = l := by
    intro g' l' hr
    unfold record at hr
    rw [h0] at hr
    by_cases hgg : g = g'
    · simp [hgg] at hr
      exact ⟨hgg, hr⟩
    · simp [hgg] at hr
  have hnon : ∀ g' o, (record S st.verdicts g' (.nonProof o)) g = some l → False := by
    intro g' o hr
    have := (hrec g' _ hr).2
    rw [← this] at hl
    cases hl
  have hres : ∀ g' r, (stepResult S st g' r).verdicts g = some l →
      g = g' ∧ resultLabel S g' r = some l := by
    intro g' r hr
    unfold stepResult at hr
    split at hr
    · rename_i l' hl'
      obtain ⟨hg, hll⟩ := hrec g' l' hr
      exact ⟨hg, hll ▸ hl'⟩
    · split at hr
      · split at hr
        · exact (hnon g' _ hr).elim
        · rw [show (lose S st g' _).verdicts g = st.verdicts g from rfl, h0] at hr
          cases hr
      · rw [h0] at hr
        cases hr
  cases e with
  | result g' r =>
    obtain ⟨hg, hlab⟩ := hres g' r h
    subst hg
    exact Or.inl ⟨r, rfl, hlab⟩
  | check g' c =>
    have hc : (stepCheck S st g' c).verdicts g = some l := h
    unfold stepCheck at hc
    split at hc
    · rename_i l' hl'
      obtain ⟨hg, hll⟩ := hrec g' l' hc
      subst hg
      exact Or.inr ⟨c, rfl, hll ▸ hl'⟩
    · split at hc
      · rw [show (lose S st g' _).verdicts g = st.verdicts g from rfl, h0] at hc
        cases hc
      · rw [h0] at hc
        cases hc
  | cacheHit g' c =>
    simp only [step] at h
    split at h
    · rename_i hval
      obtain ⟨hg, hlab⟩ := hres g' c.result h
      subst hg
      exact Or.inl ⟨c.result, by simp [delivers, hval], hlab⟩
    · rw [h0] at h
      cases h
  | raceEnd g' => exact (hnon g' _ h).elim

/-! ### The Result_Cache -/

/-- R7.1 criterion 6: a Result_Cache entry that passes its validation is
labelled as a Result received in the current Session. -/
theorem cacheHit_as_result (st : State S) (g : S.Goal) (c : CacheEvent W)
    (h : validEntry c.validation = true) :
    step S st (.cacheHit g c) = step S st (.result g c.result) := by
  simp [step, h]

/-- An entry that does not pass its validation is a miss: nothing changes. -/
theorem cacheHit_invalid (st : State S) (g : S.Goal) (c : CacheEvent W)
    (h : validEntry c.validation = false) : step S st (.cacheHit g c) = st := by
  simp [step, h]

/-! ### The information order -/

theorem rank_injective (a b : Outcome) (h : a.rank = b.rank) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [Outcome.rank] at h)

theorem better_le_left (b o : Outcome) : (better b o).rank ≤ b.rank := by
  unfold better; split <;> omega

theorem better_le_right (b o : Outcome) : (better b o).rank ≤ o.rank := by
  unfold better; split <;> omega

theorem foldl_better_le_init (os : List Outcome) : ∀ b, (os.foldl better b).rank ≤ b.rank := by
  induction os with
  | nil => intro b; exact Nat.le_refl _
  | cons o os ih => intro b; exact Nat.le_trans (ih _) (better_le_left b o)

theorem foldl_better_le_mem (os : List Outcome) :
    ∀ b o, o ∈ os → (os.foldl better b).rank ≤ o.rank := by
  induction os with
  | nil => intro b o h; cases h
  | cons x os ih =>
    intro b o h
    cases h with
    | head => exact Nat.le_trans (foldl_better_le_init os _) (better_le_right b _)
    | tail _ h => exact ih _ o h

theorem foldl_better_mem (os : List Outcome) :
    ∀ b, os.foldl better b = b ∨ os.foldl better b ∈ os := by
  induction os with
  | nil => intro b; exact Or.inl rfl
  | cons x os ih =>
    intro b
    cases ih (better b x) with
    | inl h =>
      rw [List.foldl_cons, h]
      unfold better
      split
      · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inl rfl
    | inr h => exact Or.inr (List.mem_cons_of_mem _ h)

/-- `mostInformative` is at least as informative as every outcome of its
list (P7.2.4). -/
theorem mostInformative_le (os : List Outcome) (o : Outcome) (h : o ∈ os) :
    (mostInformative os).rank ≤ o.rank :=
  foldl_better_le_mem os _ o h

/-- It is an outcome of the list, or unresolved. -/
theorem mostInformative_mem (os : List Outcome) :
    mostInformative os = .unresolved ∨ mostInformative os ∈ os :=
  foldl_better_mem os _

end DP

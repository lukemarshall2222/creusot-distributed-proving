/-
Certificate composition (R5.2): the Lemma proofs and the instantiations of
the hints are put in the place of the assumptions of the target proof that
they justify, so that the composed proof has no open assumption but the
assertions of the target problem.

`Supply sig Γ Xs` is what `compose_plan` orders and the proof producers
give: formulas `Xs`, the latest first, each with a proof from `Γ` and the
formulas before it, or as an instance of a universally quantified member
of `Γ` with closed terms.
-/
import DP.Proof

namespace DP

inductive Supply (sig : Signature) (Γ : List Term) : List Term → Type where
  | none : Supply sig Γ []
  /-- A Lemma with its proof: case (a) of P5.2.1. -/
  | lemma {Xs : List Term} {X : Term} : Supply sig Γ Xs → Proof sig (Xs ++ Γ) X → Supply sig Γ (X :: Xs)
  /-- A hint with its recomputed instance: case (b) of P5.2.1. -/
  | hint {Xs : List Term} {h X : Term} : Supply sig Γ Xs → h ∈ Γ → Instance sig h X → Supply sig Γ (X :: Xs)

/-- A Lemma that comes with a refutation of its Lemma problem (R5.1). -/
def Supply.refuted {sig : Signature} {Γ Xs : List Term} {X : Term} (s : Supply sig Γ Xs)
    (π : Proof sig (.not X :: (Xs ++ Γ)) .fls) : Supply sig Γ (X :: Xs) :=
  .lemma s (.ofRefutation π)

/-- `compose`: each supplied formula is discharged by a scope around the
proof so far, and the resulting implication is applied to the formula's
own proof. The last one goes first, because it may use those before it. -/
noncomputable def compose {sig : Signature} {Γ : List Term} {t : Term} :
    {Xs : List Term} → Supply sig Γ Xs → Proof sig (Xs ++ Γ) t → Proof sig Γ t
  | _, .none, π => π
  | _, .lemma s πX, π => compose s (.modusPonens (.scope π) πX)
  | _, .hint s hin hi, π =>
    compose s (.modusPonens (.scope π) (.instantiate hi (.assume (List.mem_append_right _ hin))))

/-- P5.2.1: for any supply over the assertions of a problem and any proof
of false from the assertions and what is supplied, the composed proof is a
derivation of false from the assertions alone, and the problem has no
model. Nothing is assumed of who made the proofs. -/
theorem compose_sound (p : Problem) {Xs : List Term} (s : Supply p.sig p.assertions Xs)
    (π : Proof p.sig (Xs ++ p.assertions) .fls) :
    Derives p.sig p.assertions .fls ∧ Unsat p :=
  have h := (compose s π).derives
  ⟨h, derives_false_unsat p p.assertions (fun _ ha => ha) h⟩

/-- Everything that is supplied is entailed by the assertions. -/
theorem supply_entailed {sig : Signature} {Γ : List Term} :
    {Xs : List Term} → Supply sig Γ Xs → ∀ X, X ∈ Xs → Entails sig Γ X
  | _, .none, _, hX => absurd hX List.not_mem_nil
  | _, .lemma s πX, X, hX => by
    cases hX with
    | head => exact (compose s πX).sound
    | tail _ hX => exact supply_entailed s X hX
  | _, .hint s hin hi, X, hX => by
    cases hX with
    | head => exact (Proof.instantiate hi (.assume hin)).sound
    | tail _ hX => exact supply_entailed s X hX

/-- A check that the theorem is about something: from `p` and `p → q` and
`¬ q` the Lemma `q` is supplied, and the target proof uses the Lemma and
not `p`. -/
example (sig : Signature) (a b : Term) :
    Unsat { sig, assertions := [a, .imp a b, .imp b .fls] } :=
  (compose_sound { sig, assertions := [a, .imp a b, .imp b .fls] } (Xs := [b])
    (.lemma .none (.modusPonens (a := a) (.assume (by simp)) (.assume (by simp))))
    (.modusPonens (a := b) (.assume (by simp)) (.assume (by simp)))).2

end DP

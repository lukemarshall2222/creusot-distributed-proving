/-
The abstract proof calculus (AS-12): proofs with open assumptions, scopes
that discharge one, instantiation of a universally quantified assumption
with closed terms, and the steps of valid rules; and its soundness.

`Proof sig A t` is a proof of `t` whose open assumptions are members of
`A`. It is data, so `DP/Compose.lean` can build one proof from others.
Every proof is a derivation of `DP/Model.lean` (`Proof.derives`), so what
is proved is entailed by the open assumptions (`Proof.sound`).

The rules of a Checkable_Proof_Format are the valid rules of the model:
that the checker's signature files contain no other is what `CheckerSound`
stands for (TB-3, TB-4, TB-11).
-/
import DP.Model

namespace DP

/-! ### Substitution -/

mutual
/-- `t` in place of the free occurrences of the variable `x`. Nothing is
renamed: the terms that are put in are ground, so no quantifier captures
a variable of them. -/
def subst (x : Nat) (t : Term) : Term → Term
  | .var y => if y = x then t else .var y
  | .app f args => .app f (substArgs x t args)
  | .int n => .int n
  | .tru => .tru
  | .fls => .fls
  | .not a => .not (subst x t a)
  | .and a b => .and (subst x t a) (subst x t b)
  | .or a b => .or (subst x t a) (subst x t b)
  | .imp a b => .imp (subst x t a) (subst x t b)
  | .eq a b => .eq (subst x t a) (subst x t b)
  | .ite c a b => .ite (subst x t c) (subst x t a) (subst x t b)
  | .all y s b => .all y s (if y = x then b else subst x t b)
  | .ex y s b => .ex y s (if y = x then b else subst x t b)
def substArgs (x : Nat) (t : Term) : Args → Args
  | .nil => .nil
  | .cons a as => .cons (subst x t a) (substArgs x t as)
end

/-- The value of a term does not depend on the assignment. -/
def Constant (t : Term) : Prop :=
  ∀ (D : Type) (I : Interp D) (ρ ρ' : Nat → D), eval I ρ t = eval I ρ' t

theorem update_shadow {D : Type} (ρ : Nat → D) (x : Nat) (d e : D) :
    update (update ρ x d) x e = update ρ x e := by
  funext y
  simp only [update]
  split <;> rfl

theorem update_comm {D : Type} (ρ : Nat → D) (x y : Nat) (d e : D) (h : y ≠ x) :
    update (update ρ x d) y e = update (update ρ y e) x d := by
  funext z
  simp only [update]
  by_cases h1 : z = y
  · by_cases h2 : z = x
    · exact absurd (h1 ▸ h2) h
    · simp [h1, h]
  · by_cases h2 : z = x
    · simp only [if_neg h1, if_pos h2]
    · simp only [if_neg h1, if_neg h2]

theorem ite_same {α : Type} {c d : Prop} {_ : Decidable c} {_ : Decidable d} (h : c ↔ d) (a b : α) :
    (if c then a else b) = if d then a else b := by
  by_cases hc : c
  · rw [if_pos hc, if_pos (h.mp hc)]
  · rw [if_neg hc, if_neg (fun hd => hc (h.mpr hd))]

mutual
/-- Substitution in the term is an update of the assignment. -/
theorem eval_subst {D : Type} (I : Interp D) (x : Nat) (t : Term) (ht : Constant t) :
    ∀ (b : Term) (ρ : Nat → D), eval I ρ (subst x t b) = eval I (update ρ x (eval I ρ t)) b
  | .var y, ρ => by
    simp only [subst, eval, update]
    split
    · rfl
    · simp only [eval]
  | .app f args, ρ => by simp only [subst, eval, evalArgs_subst I x t ht args ρ]
  | .int n, ρ => by simp only [subst, eval]
  | .tru, ρ => by simp only [subst, eval]
  | .fls, ρ => by simp only [subst, eval]
  | .not a, ρ => by simp only [subst, eval]; rw [eval_subst I x t ht a ρ]
  | .and a b, ρ => by simp only [subst, eval]; rw [eval_subst I x t ht a ρ, eval_subst I x t ht b ρ]
  | .or a b, ρ => by simp only [subst, eval]; rw [eval_subst I x t ht a ρ, eval_subst I x t ht b ρ]
  | .imp a b, ρ => by simp only [subst, eval]; rw [eval_subst I x t ht a ρ, eval_subst I x t ht b ρ]
  | .eq a b, ρ => by simp only [subst, eval]; rw [eval_subst I x t ht a ρ, eval_subst I x t ht b ρ]
  | .ite c a b, ρ => by
    simp only [subst, eval]
    rw [eval_subst I x t ht c ρ, eval_subst I x t ht a ρ, eval_subst I x t ht b ρ]
  | .all y s b, ρ => by
    have body : ∀ d, eval I (update ρ y d) (if y = x then b else subst x t b)
        = eval I (update (update ρ x (eval I ρ t)) y d) b := by
      intro d
      by_cases h : y = x
      · rw [if_pos h, h, update_shadow]
      · rw [if_neg h, eval_subst I x t ht b, ht D I (update ρ y d) ρ, update_comm ρ x y _ d h]
    simp only [subst, eval]
    exact ite_same (forall_congr' fun d => by rw [body d]) _ _
  | .ex y s b, ρ => by
    have body : ∀ d, eval I (update ρ y d) (if y = x then b else subst x t b)
        = eval I (update (update ρ x (eval I ρ t)) y d) b := by
      intro d
      by_cases h : y = x
      · rw [if_pos h, h, update_shadow]
      · rw [if_neg h, eval_subst I x t ht b, ht D I (update ρ y d) ρ, update_comm ρ x y _ d h]
    simp only [subst, eval]
    exact ite_same (exists_congr fun d => by rw [body d]) _ _

theorem evalArgs_subst {D : Type} (I : Interp D) (x : Nat) (t : Term) (ht : Constant t) :
    ∀ (as : Args) (ρ : Nat → D), evalArgs I ρ (substArgs x t as) = evalArgs I (update ρ x (eval I ρ t)) as
  | .nil, ρ => by simp only [substArgs, evalArgs]
  | .cons a as, ρ => by simp only [substArgs, evalArgs, eval_subst I x t ht a ρ, evalArgs_subst I x t ht as ρ]
end

/-! ### Closed, well-sorted terms -/

/-- The signature has the symbol with these argument sorts and this
result sort. -/
inductive Declares (sig : Signature) : Sym → List Srt → Srt → Prop where
  | function {f : Sym} {args : List Srt} {res : Srt} : (f, args, res) ∈ sig.funs → Declares sig f args res
  | defined {d : Definition} : d ∈ sig.defs → Declares sig d.name (d.params.map (·.2)) d.result
  | recursive {group : List Definition} {d : Definition} : group ∈ sig.recs → d ∈ group →
      Declares sig d.name (d.params.map (·.2)) d.result
  | constructor {dt : Datatype} {c : Constructor} : dt ∈ sig.datatypes → c ∈ dt.constructors →
      Declares sig c.name (c.selectors.map (·.2)) dt.name
  | intBin {f : Sym} {op : Int → Int → Int} : sig.ints = true → (f, op) ∈ intBin →
      Declares sig f ["Int", "Int"] "Int"
  | intNeg : sig.ints = true → Declares sig "-" ["Int"] "Int"

mutual
/-- A term without variables, of this sort. -/
inductive Ground (sig : Signature) : Term → Srt → Prop where
  | app {f : Sym} {args : Args} {sorts : List Srt} {res : Srt} :
      Declares sig f sorts res → GroundArgs sig args sorts → Ground sig (.app f args) res
  | int (n : Int) : sig.ints = true → Ground sig (.int n) "Int"
  | tru : Ground sig .tru "Bool"
  | fls : Ground sig .fls "Bool"
  | not {a : Term} : Ground sig a "Bool" → Ground sig (.not a) "Bool"
  | and {a b : Term} : Ground sig a "Bool" → Ground sig b "Bool" → Ground sig (.and a b) "Bool"
  | or {a b : Term} : Ground sig a "Bool" → Ground sig b "Bool" → Ground sig (.or a b) "Bool"
  | imp {a b : Term} : Ground sig a "Bool" → Ground sig b "Bool" → Ground sig (.imp a b) "Bool"
  | eq {a b : Term} {s : Srt} : Ground sig a s → Ground sig b s → Ground sig (.eq a b) "Bool"
  | ite {c a b : Term} {s : Srt} : Ground sig c "Bool" → Ground sig a s → Ground sig b s →
      Ground sig (.ite c a b) s
inductive GroundArgs (sig : Signature) : Args → List Srt → Prop where
  | nil : GroundArgs sig .nil []
  | cons {a : Term} {as : Args} {s : Srt} {ss : List Srt} :
      Ground sig a s → GroundArgs sig as ss → GroundArgs sig (.cons a as) (s :: ss)
end

theorem declares_dom {sig : Signature} {f : Sym} {args : List Srt} {res : Srt} (h : Declares sig f args res)
    {D : Type} {I : Interp D} (hm : Models I sig) (ds : List D) (hds : WellSorted I args ds) :
    I.dom res (I.fn f ds) := by
  cases h with
  | function hin => exact hm.funs _ _ _ hin ds hds
  | defined hin => exact (hm.defs _ hin ds hds).1
  | recursive hg hin => exact (hm.recs _ hg _ hin ds hds).1
  | constructor hdt hc => exact (hm.datatypes _ hdt).constructs _ hc ds hds
  | intBin hi hin =>
    have ih := hm.ints hi
    match ds, hds with
    | [a, b], ⟨ha, hb, _⟩ =>
      obtain ⟨m, rfl⟩ := (ih.carrier a).mp ha
      obtain ⟨n, rfl⟩ := (ih.carrier b).mp hb
      rw [ih.bin _ _ hin]
      exact (ih.carrier _).mpr ⟨_, rfl⟩
  | intNeg hi =>
    have ih := hm.ints hi
    match ds, hds with
    | [a], ⟨ha, _⟩ =>
      obtain ⟨m, rfl⟩ := (ih.carrier a).mp ha
      rw [ih.neg]
      exact (ih.carrier _).mpr ⟨_, rfl⟩

mutual
/-- The value of a ground term is of its sort. -/
theorem ground_dom {sig : Signature} {D : Type} {I : Interp D} (hm : Models I sig) (ρ : Nat → D) :
    ∀ {t : Term} {s : Srt}, Ground sig t s → I.dom s (eval I ρ t)
  | _, _, .app hd hargs => by
    simp only [eval]
    exact declares_dom hd hm _ (groundArgs_dom hm ρ hargs)
  | _, _, .int n hi => by
    simp only [eval]
    exact ((hm.ints hi).carrier _).mpr ⟨n, rfl⟩
  | _, _, .tru => by simp only [eval]; exact (hm.bool _).mpr (Or.inl rfl)
  | _, _, .fls => by simp only [eval]; exact (hm.bool _).mpr (Or.inr rfl)
  | _, _, .not _ => by simp only [eval]; rw [hm.bool]; split <;> simp
  | _, _, .and _ _ => by simp only [eval]; rw [hm.bool]; split <;> simp
  | _, _, .or _ _ => by simp only [eval]; rw [hm.bool]; split <;> simp
  | _, _, .imp _ _ => by simp only [eval]; rw [hm.bool]; split <;> simp
  | _, _, .eq _ _ => by simp only [eval]; rw [hm.bool]; split <;> simp
  | _, _, .ite _ ha hb => by
    simp only [eval]
    split
    · exact ground_dom hm ρ ha
    · exact ground_dom hm ρ hb
theorem groundArgs_dom {sig : Signature} {D : Type} {I : Interp D} (hm : Models I sig) (ρ : Nat → D) :
    ∀ {as : Args} {ss : List Srt}, GroundArgs sig as ss → WellSorted I ss (evalArgs I ρ as)
  | _, _, .nil => by simp only [evalArgs, WellSorted, Pointwise]
  | _, _, .cons ha has => by
    simp only [evalArgs, WellSorted, Pointwise]
    exact ⟨ground_dom hm ρ ha, groundArgs_dom hm ρ has⟩
end

mutual
/-- A ground term has no variable whose value could matter. -/
theorem ground_constant {sig : Signature} {D : Type} (I : Interp D) (ρ ρ' : Nat → D) :
    ∀ {t : Term} {s : Srt}, Ground sig t s → eval I ρ t = eval I ρ' t
  | _, _, .app _ hargs => by simp only [eval, groundArgs_constant I ρ ρ' hargs]
  | _, _, .int _ _ => by simp only [eval]
  | _, _, .tru => by simp only [eval]
  | _, _, .fls => by simp only [eval]
  | _, _, .not ha => by simp only [eval]; rw [ground_constant I ρ ρ' ha]
  | _, _, .and ha hb => by simp only [eval]; rw [ground_constant I ρ ρ' ha, ground_constant I ρ ρ' hb]
  | _, _, .or ha hb => by simp only [eval]; rw [ground_constant I ρ ρ' ha, ground_constant I ρ ρ' hb]
  | _, _, .imp ha hb => by simp only [eval]; rw [ground_constant I ρ ρ' ha, ground_constant I ρ ρ' hb]
  | _, _, .eq ha hb => by simp only [eval]; rw [ground_constant I ρ ρ' ha, ground_constant I ρ ρ' hb]
  | _, _, .ite hc ha hb => by
    simp only [eval]
    rw [ground_constant I ρ ρ' hc, ground_constant I ρ ρ' ha, ground_constant I ρ ρ' hb]
theorem groundArgs_constant {sig : Signature} {D : Type} (I : Interp D) (ρ ρ' : Nat → D) :
    ∀ {as : Args} {ss : List Srt}, GroundArgs sig as ss → evalArgs I ρ as = evalArgs I ρ' as
  | _, _, .nil => by simp only [evalArgs]
  | _, _, .cons ha has => by simp only [evalArgs, ground_constant I ρ ρ' ha, groundArgs_constant I ρ ρ' has]
end

/-! ### Instances -/

/-- The second formula is `φ[t̄/x̄]` where the first is `∀ x̄. φ` and `t̄`
are closed terms of the sorts of `x̄`. -/
inductive Instance (sig : Signature) : Term → Term → Prop where
  | matrix (t : Term) : Instance sig t t
  | specialize {x : Nat} {s : Srt} {body t inst : Term} : Ground sig t s →
      Instance sig (subst x t body) inst → Instance sig (.all x s body) inst

theorem instance_entailed {sig : Signature} {h inst : Term} (hi : Instance sig h inst) :
    Entails sig [h] inst := by
  induction hi with
  | matrix t => exact fun _ _ _ _ hA => hA t (List.mem_singleton.mpr rfl)
  | @specialize x s body t inst hground _ ih =>
    intro D I hm ρ hA
    apply ih D I hm ρ
    intro a ha
    rw [List.mem_singleton.mp ha]
    have hall := hA _ (List.mem_singleton.mpr rfl)
    unfold holds at hall ⊢
    rw [eval_subst I x t (fun D I ρ ρ' => ground_constant I ρ ρ' hground) body ρ]
    simp only [eval] at hall
    split at hall
    · rename_i hbody
      exact hbody _ (ground_dom hm ρ hground)
    · exact absurd hall.symm hm.tt_ne_ff

/-! ### The calculus -/

/-- Proofs of a formula from open assumptions. -/
inductive Proof (sig : Signature) : List Term → Term → Type where
  /-- An open assumption. -/
  | assume {A : List Term} {t : Term} : t ∈ A → Proof sig A t
  /-- A step of a valid rule. -/
  | step {A : List Term} (r : Rule) : r.Valid sig → (∀ p, p ∈ r.premises → Proof sig A p) →
      Proof sig A r.conclusion
  /-- A scope: the assumption `a` is open in the inner proof alone. -/
  | scope {A : List Term} {a t : Term} : Proof sig (a :: A) t → Proof sig A (.imp a t)
  /-- The instantiation of a universally quantified formula. -/
  | instantiate {A : List Term} {h inst : Term} : Instance sig h inst → Proof sig A h → Proof sig A inst

/-- Modus ponens. -/
def mpRule (a t : Term) : Rule where
  premises := [.imp a t, a]
  conclusion := t

theorem mpRule_valid (sig : Signature) (a t : Term) : (mpRule a t).Valid sig := by
  intro D I hm ρ hp
  have himp : holds I ρ (.imp a t) := hp _ (by simp [mpRule])
  have ha : holds I ρ a := hp _ (by simp [mpRule])
  exact (holds_imp hm.tt_ne_ff ρ a t).mp himp ha

/-- From a refutation of `¬ t`, `t`. -/
def contradictionRule (t : Term) : Rule where
  premises := [.imp (.not t) .fls]
  conclusion := t

theorem contradictionRule_valid (sig : Signature) (t : Term) : (contradictionRule t).Valid sig := by
  intro D I hm ρ hp
  have himp : holds I ρ (.imp (.not t) .fls) := hp _ (by simp [contradictionRule])
  apply Classical.byContradiction
  intro hn
  refine not_holds_fls hm.tt_ne_ff ρ ((holds_imp hm.tt_ne_ff ρ _ _).mp himp ?_)
  unfold holds at hn ⊢
  simp only [contradictionRule] at hn
  simp only [eval]
  exact if_neg hn

open Classical in
/-- A proof of `a` in the place of the assumption `a` of a scope. -/
noncomputable def Proof.modusPonens {sig : Signature} {A : List Term} {a t : Term}
    (himp : Proof sig A (.imp a t)) (ha : Proof sig A a) : Proof sig A t :=
  .step (mpRule a t) (mpRule_valid sig a t) fun p hp =>
    if h : p = .imp a t then h ▸ himp
    else
      have h' : p = a := by
        simp only [mpRule, List.mem_cons, List.not_mem_nil, or_false] at hp
        exact hp.resolve_left h
      h' ▸ ha

/-- What a refutation of a Lemma problem gives: the Lemma. -/
def Proof.ofRefutation {sig : Signature} {A : List Term} {t : Term}
    (h : Proof sig (.not t :: A) .fls) : Proof sig A t :=
  .step (contradictionRule t) (contradictionRule_valid sig t) fun p hp =>
    have h' : p = .imp (.not t) .fls := by
      simpa only [contradictionRule, List.mem_singleton] using hp
    h' ▸ .scope h

theorem Derives.mono {sig : Signature} {A B : List Term} {t : Term} (h : Derives sig A t)
    (hsub : ∀ a, a ∈ A → a ∈ B) : Derives sig B t := by
  induction h generalizing B with
  | assume hin => exact .assume (hsub _ hin)
  | rule r hv _ ih => exact .rule r hv (fun p hp => ih p hp hsub)
  | discharge _ ih =>
    refine .discharge (ih ?_)
    intro x hx
    cases hx with
    | head => exact .head _
    | tail _ hx => exact .tail _ (hsub x hx)

/-- Every proof is a derivation of the model. -/
theorem Proof.derives {sig : Signature} {A : List Term} {t : Term} (π : Proof sig A t) : Derives sig A t := by
  induction π with
  | assume hin => exact .assume hin
  | step r hv _ ih => exact .rule r hv ih
  | scope _ ih => exact .discharge ih
  | @instantiate A h inst hi _ ih =>
    refine .rule ⟨[h], inst⟩ (fun D I hm ρ hp => instance_entailed hi D I hm ρ hp) ?_
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact ih

/-- Soundness: what is proved is entailed by the open assumptions. -/
theorem Proof.sound {sig : Signature} {A : List Term} {t : Term} (π : Proof sig A t) : Entails sig A t :=
  derives_sound π.derives

end DP

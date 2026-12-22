/-
Checks of the definitions of `DP/Model.lean` (AS-12) on small problems:
the definition of a model is not empty, an underspecified operation is
the model's choice, and the interpreted part of the integers is not.

The first part checks the integers. The second part has the theorems of
P3.4.12: `model_defined_symbols`, that two definitions of one symbol with
different bodies are told apart, and `model_div_zero_unspecified`, that
there are two models of the integers and the reals that differ in
`(div x 0)`, `(mod x 0)` and `(/ x 0.0)`. The reals of the second one are
the rational numbers of Lean's own library, which satisfy the axioms of
`RealsHold`.
-/
import DP.Model
import DP.Admission

namespace DP.Sanity

open DP

/-- The signature of a problem in a logic of integers with nothing
declared. -/
def sig : Signature where
  sorts := []
  sortDefs := []
  funs := []
  defs := []
  recs := []
  datatypes := []
  ints := true
  reals := false

/-- The functions of the integers, with `z` for `div` and `mod` by zero. -/
def fn (z : Int) (f : Sym) (ds : List Int) : Int :=
  match ds with
  | [a, b] =>
    if f = "+" then a + b
    else if f = "-" then a - b
    else if f = "*" then a * b
    else if f = "div" then (if b = 0 then z else Int.ediv a b)
    else if f = "mod" then (if b = 0 then z else Int.emod a b)
    else if f = "<=" then (if a ≤ b then 1 else 0)
    else if f = "<" then (if a < b then 1 else 0)
    else if f = ">=" then (if b ≤ a then 1 else 0)
    else if f = ">" then (if b < a then 1 else 0)
    else 0
  | [a] => if f = "-" then -a else if f = "abs" then (Int.natAbs a : Int) else 0
  | _ => 0

/-- An interpretation over the integers: true is 1, false is 0. -/
def interp (z : Int) : Interp Int where
  dom := fun s d => if s = "Bool" then d = 1 ∨ d = 0 else True
  fn := fn z
  tt := 1
  ff := 0
  ofInt := id

theorem ints (z : Int) : IntsHold (interp z) where
  carrier := by intro d; simp [interp]
  injective := fun _ _ h => h
  bin := by
    intro f op h
    simp [intBin] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro a b <;> simp [interp, fn]
  rel := by
    intro f r h
    simp [intRel] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro a b <;> simp [interp, fn]
  neg := by intro a; simp [interp, fn]
  abs := by intro a; simp [interp, fn]
  div := by intro a b hb; simp [interp, fn, hb]
  mod := by intro a b hb; simp [interp, fn, hb]
  div_zero := by intro a; simp [interp]
  mod_zero := by intro a; simp [interp]

/-- The definition of a model is not empty: every choice of `z` gives a
model of the signature. -/
theorem models (z : Int) : Models (interp z) sig where
  tt_ne_ff := by simp [interp]
  bool := by intro d; simp [interp]
  inhabited := by intro s; exact ⟨0, by simp [interp]⟩
  sortDefs := by intro a b h; simp [sig] at h
  funs := by intro f args res h; simp [sig] at h
  defs := by intro d h; simp [sig] at h
  recs := by intro group h; simp [sig] at h
  datatypes := by intro dt h; simp [sig] at h
  ints := fun _ => ints z
  reals := by intro h; simp [sig] at h

/-- `(div 1 0)`. -/
def divByZero : Term := .app "div" (.cons (.int 1) (.cons (.int 0) .nil))

/-- Integer division by zero is the model's choice: that `(div 1 0)` is
`0` has a model, and that it is not `0` has one too. Lean's own `1 / 0 = 0`
is not built into the logic. -/
theorem div_by_zero_is_free :
    Sat ⟨sig, [.eq divByZero (.int 0)]⟩ ∧ Sat ⟨sig, [.not (.eq divByZero (.int 0))]⟩ := by
  constructor
  · refine ⟨Int, interp 0, fun _ => 0, models 0, ?_⟩
    intro a ha
    simp at ha
    subst ha
    simp [holds, eval, evalArgs, divByZero, interp, fn]
  · refine ⟨Int, interp 1, fun _ => 0, models 1, ?_⟩
    intro a ha
    simp at ha
    subst ha
    simp [holds, eval, evalArgs, divByZero, interp, fn]

/-- The interpreted part is not a choice: `(not (= (+ 1 1) 2))` has no
model. -/
theorem one_plus_one :
    Unsat ⟨sig, [.not (.eq (.app "+" (.cons (.int 1) (.cons (.int 1) .nil))) (.int 2))]⟩ := by
  intro ⟨D, I, ρ, hm, hall⟩
  have hb := (hm.ints rfl).bin "+" (fun a b => a + b) (by simp [intBin]) 1 1
  have h := hall _ (List.mem_singleton.mpr rfl)
  simp [holds, eval, evalArgs, hb] at h
  exact hm.tt_ne_ff h.symm

/-! ### Defined symbols (P3.4.12 a) -/

/-- The integers of `interp 0`, with the constant `k` as `v`. -/
def interpK (v : Int) : Interp Int where
  dom := (interp 0).dom
  fn := fun f ds => if f = "k" ∧ ds = [] then v else fn 0 f ds
  tt := 1
  ff := 0
  ofInt := id

theorem intsK (v : Int) : IntsHold (interpK v) where
  carrier := by intro d; simp [interpK, interp]
  injective := fun _ _ h => h
  bin := by
    intro f op h a b
    have := (ints 0).bin f op h a b
    simpa [interpK, interp] using this
  rel := by
    intro f r h a b
    have := (ints 0).rel f r h a b
    simpa [interpK, interp] using this
  neg := by intro a; simp [interpK, fn]
  abs := by intro a; simp [interpK, fn]
  div := by intro a b hb; simp [interpK, fn, hb]
  mod := by intro a b hb; simp [interpK, fn, hb]
  div_zero := by intro a; simp [interpK, interp]
  mod_zero := by intro a; simp [interpK, interp]

/-- `(define-fun k () Int v)`. -/
def defK (v : Int) : Definition := { name := "k", params := [], result := "Int", body := .int v }

/-- A Printed_Goal in a logic of integers that defines `k` as `v` and
declares nothing else. -/
def sigK (v : Int) : Signature :=
  { sorts := [], sortDefs := [], funs := [], defs := [defK v], recs := [], datatypes := [],
    ints := true, reals := false }

theorem modelsK (v : Int) : Models (interpK v) (sigK v) where
  tt_ne_ff := by simp [interpK]
  bool := by intro d; simp [interpK, interp]
  inhabited := by intro s; exact ⟨0, by simp [interpK, interp]⟩
  sortDefs := by intro a b h; simp [sigK] at h
  funs := by intro f args res h; simp [sigK] at h
  defs := by
    intro d h
    simp [sigK] at h
    subst h
    intro ds hds
    cases ds with
    | nil =>
      refine ⟨by simp [interpK, interp, defK], ?_⟩
      intro ρ
      simp [defK, interpK, eval]
    | cons d ds => simp [defK, WellSorted, Pointwise] at hds
  recs := by intro group h; simp [sigK] at h
  datatypes := by intro dt h; simp [sigK] at h
  ints := fun _ => intsK v
  reals := by intro h; simp [sigK] at h

/-- `(= k 1)`. -/
def kIsOne : Term := .eq (.app "k" .nil) (.int 1)

/-- Defined symbols are told apart by their bodies (P3.4.12 a). With
`(define-fun k () Int 1)` in the source and `(define-fun k () Int 2)` in
the target, the Lemma `(= k 1)` with an empty Dependency_Set follows from
the source and does not follow from the target; and `admission_sound`
does not say that it does, because its premises fail: `k` does not have
identical declarations, so no signature is a part of the target that the
source entails the Lemma from. -/
theorem model_defined_symbols :
    Entails (sigK 1) [] kIsOne ∧ ¬ Entails (sigK 2) [] kIsOne
      ∧ ¬ ∃ shared, Admission.Part shared (sigK 2) ∧ Admission.Expands shared (sigK 1) [kIsOne] := by
  have hsource : Entails (sigK 1) [] kIsOne := by
    intro D I hm ρ _
    have hdef := (hm.defs (defK 1) (by simp [sigK]) [] (by simp [defK, WellSorted, Pointwise])).2 ρ
    simp [defK, bind, eval] at hdef
    simp [kIsOne, holds, eval, evalArgs, hdef]
  have htarget : ¬ Entails (sigK 2) [] kIsOne := by
    intro h
    have := h Int (interpK 2) (modelsK 2) (fun _ => 0) (fun _ ha => by cases ha)
    simp [kIsOne, holds, eval, evalArgs, interpK] at this
  refine ⟨hsource, htarget, ?_⟩
  intro ⟨shared, hpart, hlocal⟩
  exact htarget (Admission.entails_of_part hpart (Admission.entails_shared hlocal hsource))

/-! ### Division by zero in the integers and the reals (P3.4.12 b) -/

/-- The carrier of a model of the integers and the reals: an integer,
which also stands for a truth value, or a rational number. -/
inductive Val where
  | int (n : Int)
  | real (q : Rat)
  deriving DecidableEq

/-- The functions of the integers and of the reals, with `z` for `div`
and `mod` by zero and `w` for `/` by zero. -/
def fnR (z : Int) (w : Rat) (f : Sym) (ds : List Val) : Val :=
  match ds with
  | [.int a, .int b] => .int (fn z f [a, b])
  | [.int a] => if f = "to_real" then .real a else .int (fn z f [a])
  | [.real x, .real y] =>
    if f = "+" then .real (x + y)
    else if f = "-" then .real (x - y)
    else if f = "*" then .real (x * y)
    else if f = "/" then .real (if y = 0 then w else x / y)
    else if f = "<=" then (if x ≤ y then .int 1 else .int 0)
    else if f = "<" then (if x < y then .int 1 else .int 0)
    else .real 0
  | [.real x] => if f = "-" then .real (-x) else .real 0
  | [] => if f = "0.0" then .real 0 else if f = "1.0" then .real 1 else .int 0
  | _ => .int 0

def domR (s : Srt) (d : Val) : Prop :=
  if s = "Bool" then d = .int 1 ∨ d = .int 0
  else if s = "Int" then ∃ n, d = .int n
  else if s = "Real" then ∃ q, d = .real q
  else True

/-- An interpretation of the integers and the reals. -/
def interpR (z : Int) (w : Rat) : Interp Val where
  dom := domR
  fn := fnR z w
  tt := .int 1
  ff := .int 0
  ofInt := .int

/-- A Printed_Goal in a logic of integers and reals with nothing
declared. -/
def sigR : Signature :=
  { sorts := [], sortDefs := [], funs := [], defs := [], recs := [], datatypes := [],
    ints := true, reals := true }

theorem intsR (z : Int) (w : Rat) : IntsHold (interpR z w) where
  carrier := by intro d; simp [interpR, domR]
  injective := by intro a b h; simpa [interpR] using h
  bin := by
    intro f op h a b
    have := (ints z).bin f op h a b
    simp [interp] at this
    simp [interpR, fnR, this]
  rel := by
    intro f r h a b
    have := (ints z).rel f r h a b
    simp [interp] at this
    simp only [interpR, fnR, this]
    split <;> rfl
  neg := by intro a; simp [interpR, fnR, fn]
  abs := by intro a; simp [interpR, fnR, fn]
  div := by intro a b hb; simp [interpR, fnR, fn, hb]
  mod := by intro a b hb; simp [interpR, fnR, fn, hb]
  div_zero := by intro a; simp [interpR, fnR, domR]
  mod_zero := by intro a; simp [interpR, fnR, domR]

theorem real_of {z : Int} {w : Rat} {d : Val} (h : (interpR z w).dom "Real" d) : ∃ q, d = .real q := by
  simpa [interpR, domR] using h

theorem le_of {x y : Rat} (h : (if x ≤ y then Val.int 1 else Val.int 0) = Val.int 1) : x ≤ y := by
  apply Classical.byContradiction
  intro hn
  simp [hn] at h

theorem realsR (z : Int) (w : Rat) : RealsHold (interpR z w) where
  closed := by
    intro f hf x y hx hy
    obtain ⟨p, rfl⟩ := real_of hx
    obtain ⟨q, rfl⟩ := real_of hy
    simp at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [interpR, fnR, domR]
  neg_closed := by
    intro x hx
    obtain ⟨p, rfl⟩ := real_of hx
    simp [interpR, fnR, domR]
  zero := by simp [interpR, fnR, domR]
  one := by simp [interpR, fnR, domR]
  zero_ne_one := by simp [interpR, fnR]
  add_comm := by
    intro x y hx hy
    obtain ⟨p, rfl⟩ := real_of hx
    obtain ⟨q, rfl⟩ := real_of hy
    simp [interpR, fnR, Rat.add_comm]
  add_assoc := by
    intro x y u hx hy hu
    obtain ⟨p, rfl⟩ := real_of hx
    obtain ⟨q, rfl⟩ := real_of hy
    obtain ⟨r, rfl⟩ := real_of hu
    simp [interpR, fnR, Rat.add_assoc]
  add_zero := by
    intro x hx
    obtain ⟨p, rfl⟩ := real_of hx
    simp [interpR, fnR, Rat.add_zero]
  add_neg := by
    intro x hx
    obtain ⟨p, rfl⟩ := real_of hx
    simp [interpR, fnR, Rat.add_neg_cancel]
  sub := by
    intro x y hx hy
    obtain ⟨p, rfl⟩ := real_of hx
    obtain ⟨q, rfl⟩ := real_of hy
    simp [interpR, fnR, Rat.sub_eq_add_neg]
  mul_comm := by
    intro x y hx hy
    obtain ⟨p, rfl⟩ := real_of hx
    obtain ⟨q, rfl⟩ := real_of hy
    simp [interpR, fnR, Rat.mul_comm]
  mul_assoc := by
    intro x y u hx hy hu
    obtain ⟨p, rfl⟩ := real_of hx
    obtain ⟨q, rfl⟩ := real_of hy
    obtain ⟨r, rfl⟩ := real_of hu
    simp [interpR, fnR, Rat.mul_assoc]
  mul_one := by
    intro x hx
    obtain ⟨p, rfl⟩ := real_of hx
    simp [interpR, fnR]
  distrib := by
    intro x y u hx hy hu
    obtain ⟨p, rfl⟩ := real_of hx
    obtain ⟨q, rfl⟩ := real_of hy
    obtain ⟨r, rfl⟩ := real_of hu
    simp [interpR, fnR, Rat.mul_add]
  div := by
    intro x y hx hy hne
    obtain ⟨p, rfl⟩ := real_of hx
    obtain ⟨q, rfl⟩ := real_of hy
    have hq : q ≠ 0 := by
      intro h
      apply hne
      simp [interpR, fnR, h]
    have key : q * (p / q) = p := by
      rw [Rat.div_def, ← Rat.mul_assoc, Rat.mul_comm q p, Rat.mul_assoc, Rat.mul_inv_cancel q hq,
        Rat.mul_one]
    simp [interpR, fnR, hq, key]
  le_bool := by
    intro x y hx hy
    obtain ⟨p, rfl⟩ := real_of hx
    obtain ⟨q, rfl⟩ := real_of hy
    simp only [interpR, fnR]
    by_cases h : p ≤ q <;> simp [h]
  le_refl := by
    intro x hx
    obtain ⟨p, rfl⟩ := real_of hx
    simp [interpR, fnR]
  le_antisymm := by
    intro x y hx hy h1 h2
    obtain ⟨p, rfl⟩ := real_of hx
    obtain ⟨q, rfl⟩ := real_of hy
    simp only [interpR, fnR] at h1 h2
    rw [Rat.le_antisymm (le_of h1) (le_of h2)]
  le_trans := by
    intro x y u hx hy hu h1 h2
    obtain ⟨p, rfl⟩ := real_of hx
    obtain ⟨q, rfl⟩ := real_of hy
    obtain ⟨r, rfl⟩ := real_of hu
    simp only [interpR, fnR] at h1 h2
    simp [interpR, fnR, Rat.le_trans (le_of h1) (le_of h2)]
  le_total := by
    intro x y hx hy
    obtain ⟨p, rfl⟩ := real_of hx
    obtain ⟨q, rfl⟩ := real_of hy
    simp only [interpR, fnR]
    cases (Rat.le_total : p ≤ q ∨ q ≤ p) with
    | inl h => left; simp [h]
    | inr h => right; simp [h]
  add_le := by
    intro x y u hx hy hu h1
    obtain ⟨p, rfl⟩ := real_of hx
    obtain ⟨q, rfl⟩ := real_of hy
    obtain ⟨r, rfl⟩ := real_of hu
    simp only [interpR, fnR] at h1
    simp [interpR, fnR, Rat.add_le_add_right.mpr (le_of h1)]
  mul_nonneg := by
    intro x y hx hy h1 h2
    obtain ⟨p, rfl⟩ := real_of hx
    obtain ⟨q, rfl⟩ := real_of hy
    simp only [interpR, fnR] at h1 h2
    simp [interpR, fnR, Rat.mul_nonneg (le_of h1) (le_of h2)]
  lt := by
    intro x y hx hy
    obtain ⟨p, rfl⟩ := real_of hx
    obtain ⟨q, rfl⟩ := real_of hy
    simp only [interpR, fnR]
    by_cases hlt : p < q
    · have h := Rat.lt_iff_le_and_ne.mp hlt
      simp [hlt, h.1, h.2]
    · by_cases hle : p ≤ q
      · have : p = q :=
          Classical.byContradiction fun hne => hlt (Rat.lt_iff_le_and_ne.mpr ⟨hle, hne⟩)
        simp [this]
      · simp [hlt, hle]
  to_real := by intro n; simp [interpR, fnR, domR]
  to_real_zero := by simp [interpR, fnR]
  to_real_one := by simp [interpR, fnR]
  to_real_add := by intro a b; simp [interpR, fnR, Rat.intCast_add]

/-- Every choice of the two values gives a model of the integers and the
reals. -/
theorem modelsR (z : Int) (w : Rat) : Models (interpR z w) sigR where
  tt_ne_ff := by simp [interpR]
  bool := by intro d; simp [interpR, domR]
  inhabited := by
    intro s
    by_cases hr : s = "Real"
    · exact ⟨.real 0, by simp [interpR, domR, hr]⟩
    · refine ⟨.int 0, ?_⟩
      by_cases hb : s = "Bool" <;> by_cases hi : s = "Int" <;> simp [interpR, domR, hb, hi, hr]
  sortDefs := by intro a b h; simp [sigR] at h
  funs := by intro f args res h; simp [sigR] at h
  defs := by intro d h; simp [sigR] at h
  recs := by intro group h; simp [sigR] at h
  datatypes := by intro dt h; simp [sigR] at h
  ints := fun _ => intsR z w
  reals := fun _ => realsR z w

/-- Division by zero is unspecified (P3.4.12 b): there are two models of
the integers and the reals, both of which satisfy the theory definitions
of SMT-LIB 2.6 as `Models` states them, that give different values to
`(div x 0)` and to `(mod x 0)` for every integer `x`, and to `(/ x 0.0)`
for every real `x`. -/
theorem model_div_zero_unspecified :
    ∃ (D : Type) (I J : Interp D), Models I sigR ∧ Models J sigR
      ∧ (∀ x, I.fn "div" [I.ofInt x, I.ofInt 0] ≠ J.fn "div" [J.ofInt x, J.ofInt 0])
      ∧ (∀ x, I.fn "mod" [I.ofInt x, I.ofInt 0] ≠ J.fn "mod" [J.ofInt x, J.ofInt 0])
      ∧ (∀ x, I.dom "Real" x → I.fn "/" [x, I.fn "0.0" []] ≠ J.fn "/" [x, J.fn "0.0" []]) := by
  refine ⟨Val, interpR 0 0, interpR 1 1, modelsR 0 0, modelsR 1 1, ?_, ?_, ?_⟩
  · intro x; simp [interpR, fnR, fn]
  · intro x; simp [interpR, fnR, fn]
  · intro x hx
    obtain ⟨p, rfl⟩ := real_of hx
    simp [interpR, fnR]

end DP.Sanity

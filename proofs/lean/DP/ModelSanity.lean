/-
Checks of the definitions of `DP/Model.lean` (AS-12) on small problems:
the definition of a model is not empty, an underspecified operation is
the model's choice, and the interpreted part of the integers is not.

These are the checks of the integers. The theorems of P3.4.12,
`model_defined_symbols` and `model_div_zero_unspecified` with the reals,
come with the admission theorems.
-/
import DP.Model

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

end DP.Sanity

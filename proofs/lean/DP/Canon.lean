/-
Canonical naming (R4.1, design C8): the two theorems of the Canonicalizer.

`canon_equisat` (P4.1.4). The canonical printed form of a Printed_Goal is
the Printed_Goal with every reference to a `:named` label replaced by the
labelled term, the labels and the other attributes removed, every bound
variable named by the place of its binder, and every declared symbol
renamed by an injective map. A structure satisfies the one exactly if a
structure satisfies the other.

`canon_injective` (P4.1.1). Two declared symbols, or two Assertions, with
one Canonical_Name were printed with the same Driver hash and
Transformation_Pipeline hash, have the same kind, and have identical
declarations or identical canonical formulas, if the hash function gives
one value to one preimage only.

The executable reference `canon` (`DP/Ref/Canon.lean`, P4.1.16) reads a
Printed_Goal to the declarations of this file and names them with
`assign`.
-/

namespace DP.Canon

/-! ## Equisatisfiability -/

/-- A term of a Printed_Goal. An atom is a bound variable, a reference to
a label or a declared symbol, in this order of precedence, as in the
Canonicalizer. Sorts, patterns and applications to several arguments are
applications here. -/
inductive Tm where
  | atom (s : String)
  | app (f a : Tm)
  /-- A binder of one variable: a quantifier, a `let`, a case of a `match`. -/
  | bind (x : String) (body : Tm)
  /-- `(! t :named l)`. -/
  | named (t : Tm) (l : String)
  /-- `(! t a)` with an attribute other than a label or a pattern. -/
  | attr (t : Tm)

/-- What a structure says of applications and binders. -/
structure Sem (D : Type) where
  ap : D → D → D
  bd : (D → D) → D
  /-- The value of a true formula. -/
  tt : D

def lookup {α : Type} : List (String × α) → String → Option α
  | [], _ => none
  | (x, d) :: rest, s => if x = s then some d else lookup rest s

/-- The value of a term: `env` the bound variables, the innermost first;
`labels` the labels defined so far, the latest first. A label stands for
its term from its definition on (SMT-LIB 2.6, section 3.6). -/
def eval {D : Type} (S : Sem D) (I : String → D) : List (String × D) → List (String × D) → Tm → D × List (String × D)
  | env, labels, .atom s =>
    match lookup env s with
    | some d => (d, labels)
    | none =>
      match lookup labels s with
      | some d => (d, labels)
      | none => (I s, labels)
  | env, labels, .app f a =>
    let (vf, l1) := eval S I env labels f
    let (va, l2) := eval S I env l1 a
    (S.ap vf va, l2)
  | env, labels, .bind x body => (S.bd fun d => (eval S I ((x, d) :: env) labels body).1, labels)
  | env, labels, .named t l =>
    let (v, l1) := eval S I env labels t
    (v, (l, v) :: l1)
  | env, labels, .attr t => eval S I env labels t

/-- The number of binders around the binder of `s`, if `s` is bound. -/
def find : List String → String → Option Nat
  | [], _ => none
  | x :: rest, s => if x = s then some rest.length else find rest s

/-- The canonical form of a term: `r` renames the declared symbols, `bv`
names a bound variable by the number of binders around its binder, `xs`
are the bound variables, the innermost first, and `labels` the canonical
forms of the labelled terms so far. -/
def canon (r : String → String) (bv : Nat → String) : List String → List (String × Tm) → Tm → Tm × List (String × Tm)
  | xs, labels, .atom s =>
    match find xs s with
    | some k => (.atom (bv k), labels)
    | none =>
      match lookup labels s with
      | some t => (t, labels)
      | none => (.atom (r s), labels)
  | xs, labels, .app f a =>
    let (f', l1) := canon r bv xs labels f
    let (a', l2) := canon r bv xs l1 a
    (.app f' a', l2)
  | xs, labels, .bind x body => (.bind (bv xs.length) (canon r bv (x :: xs) labels body).1, labels)
  | xs, labels, .named t l =>
    let (t', l1) := canon r bv xs labels t
    (t', (l, t') :: l1)
  | xs, labels, .attr t => canon r bv xs labels t

/-- No label is defined in the term. -/
def NoNamed : Tm → Prop
  | .atom _ => True
  | .app f a => NoNamed f ∧ NoNamed a
  | .bind _ body => NoNamed body
  | .named _ _ => False
  | .attr t => NoNamed t

/-- No label is defined under a binder: a Printed_Goal with such a label
has a canonicalization failure. -/
def Top : Tm → Prop
  | .atom _ => True
  | .app f a => Top f ∧ Top a
  | .bind _ body => NoNamed body
  | .named t _ => Top t
  | .attr t => Top t

/-- The bound variables of the canonical form, for those of the term. -/
def canonEnv {D : Type} (bv : Nat → String) : List (String × D) → List (String × D)
  | [] => []
  | (_, d) :: rest => (bv rest.length, d) :: canonEnv bv rest

/-- Every variable of the environment has a name of a binder place. -/
def AllBv {D : Type} (bv : Nat → String) (env : List (String × D)) : Prop :=
  ∀ p, p ∈ env → ∃ k, p.1 = bv k

theorem allBv_canonEnv {D : Type} (bv : Nat → String) (env : List (String × D)) : AllBv bv (canonEnv bv env) := by
  induction env with
  | nil => intro p hp; cases hp
  | cons head rest ih =>
    intro p hp
    cases hp with
    | head => exact ⟨rest.length, rfl⟩
    | tail _ h => exact ih p h

theorem allBv_append {D : Type} {bv : Nat → String} {a b : List (String × D)} (ha : AllBv bv a) (hb : AllBv bv b) :
    AllBv bv (a ++ b) := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact ha p h
  · exact hb p h

theorem lookup_allBv {D : Type} {r : String → String} {bv : Nat → String} (hdisj : ∀ s k, r s ≠ bv k)
    {env : List (String × D)} (h : AllBv bv env) (s : String) : lookup env (r s) = none := by
  induction env with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨x, d⟩ := head
    have hx : x ≠ r s := by
      obtain ⟨k, hk⟩ := h (x, d) (List.mem_cons_self ..)
      intro e
      exact hdisj s k (e ▸ hk)
    have hrest : AllBv bv rest := fun p hp => h p (List.mem_cons_of_mem _ hp)
    simp [lookup, hx, ih hrest]

theorem find_lt {xs : List String} {s : String} {k : Nat} (h : find xs s = some k) : k < xs.length := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
    simp only [find] at h
    split at h
    · cases h; simp
    · have := ih h; simp; omega

theorem lookup_canonEnv_ge {D : Type} {bv : Nat → String} (hbv : ∀ a b, bv a = bv b → a = b)
    (env junk : List (String × D)) (k : Nat) (hk : env.length ≤ k) :
    lookup (canonEnv bv env ++ junk) (bv k) = lookup junk (bv k) := by
  induction env with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨x, d⟩ := head
    have hne : bv rest.length ≠ bv k := by
      intro e
      have := hbv _ _ e
      simp at hk
      omega
    have : rest.length ≤ k := by simp at hk; omega
    simp [canonEnv, lookup, hne, ih this]

/-- A bound variable has the same value under its canonical name. -/
theorem lookup_bound {D : Type} {bv : Nat → String} (hbv : ∀ a b, bv a = bv b → a = b)
    (env junk : List (String × D)) (s : String) :
    (lookup env s = none ∧ find (env.map Prod.fst) s = none) ∨
    ∃ d k, lookup env s = some d ∧ find (env.map Prod.fst) s = some k ∧ lookup (canonEnv bv env ++ junk) (bv k) = some d := by
  induction env with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons head rest ih =>
    obtain ⟨x, d⟩ := head
    by_cases hx : x = s
    · refine Or.inr ⟨d, rest.length, ?_, ?_, ?_⟩
      · simp [lookup, hx]
      · simp [find, hx]
      · simp [canonEnv, lookup]
    · rcases ih with ⟨h1, h2⟩ | ⟨d', k, h1, h2, h3⟩
      · exact Or.inl ⟨by simp [lookup, hx, h1], by simp [find, hx, h2]⟩
      · refine Or.inr ⟨d', k, by simp [lookup, hx, h1], by simp [find, hx, h2], ?_⟩
        have hk : k < rest.length := by
          have := find_lt h2
          simpa using this
        have hne : bv rest.length ≠ bv k := by
          intro e
          have := hbv _ _ e
          omega
        simp [canonEnv, lookup, hne, h3]

/-- The labels of the term and those of its canonical form: the same
names in the same order, and the canonical form of a labelled term has
the value of the label under any bound variables of binder places. -/
def LabRel {D : Type} (S : Sem D) (I' : String → D) (bv : Nat → String) :
    List (String × D) → List (String × Tm) → Prop
  | [], [] => True
  | (l, d) :: ls, (m, t) :: ms =>
    l = m ∧ (∀ env, AllBv bv env → eval S I' env [] t = (d, [])) ∧ LabRel S I' bv ls ms
  | _, _ => False

theorem labRel_lookup {D : Type} {S : Sem D} {I' : String → D} {bv : Nat → String}
    {ls : List (String × D)} {ms : List (String × Tm)} (h : LabRel S I' bv ls ms) (s : String) :
    (lookup ls s = none ∧ lookup ms s = none) ∨
    ∃ d t, lookup ls s = some d ∧ lookup ms s = some t ∧ ∀ env, AllBv bv env → eval S I' env [] t = (d, []) := by
  induction ls generalizing ms with
  | nil =>
    cases ms with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | cons _ _ => cases h
  | cons head rest ih =>
    obtain ⟨l, d⟩ := head
    cases ms with
    | nil => cases h
    | cons mhead mrest =>
      obtain ⟨m, t⟩ := mhead
      obtain ⟨hlm, hval, hrest⟩ := h
      subst hlm
      by_cases hl : l = s
      · exact Or.inr ⟨d, t, by simp [lookup, hl], by simp [lookup, hl], hval⟩
      · rcases ih hrest with ⟨h1, h2⟩ | ⟨d', t', h1, h2, h3⟩
        · exact Or.inl ⟨by simp [lookup, hl, h1], by simp [lookup, hl, h2]⟩
        · exact Or.inr ⟨d', t', by simp [lookup, hl, h1], by simp [lookup, hl, h2], h3⟩

section
variable {D : Type} (S : Sem D) (I I' : String → D) (r : String → String) (bv : Nat → String)

/-- Under binders, where no label is defined: the canonical form has the
value of the term, whatever variables of binder places are bound around
it. -/
theorem eval_canon_under (hI : ∀ s, I' (r s) = I s) (hbv : ∀ a b, bv a = bv b → a = b) (hdisj : ∀ s k, r s ≠ bv k)
    (ls : List (String × D)) (ms : List (String × Tm)) (hl : LabRel S I' bv ls ms) (t : Tm) (ht : NoNamed t) :
    ∀ (env junk : List (String × D)), AllBv bv junk →
      eval S I env ls t = ((eval S I env ls t).1, ls) ∧
      canon r bv (env.map Prod.fst) ms t = ((canon r bv (env.map Prod.fst) ms t).1, ms) ∧
      eval S I' (canonEnv bv env ++ junk) [] (canon r bv (env.map Prod.fst) ms t).1 = ((eval S I env ls t).1, []) := by
  induction t with
  | atom s =>
    intro env junk hjunk
    rcases lookup_bound hbv env junk s with ⟨h1, h2⟩ | ⟨d, k, h1, h2, h3⟩
    · rcases labRel_lookup hl s with ⟨h4, h5⟩ | ⟨d, t, h4, h5, h6⟩
      · have hmiss : lookup (canonEnv bv env ++ junk) (r s) = none :=
          lookup_allBv hdisj (allBv_append (allBv_canonEnv bv env) hjunk) s
        simp [eval, canon, h1, h2, h4, h5, hmiss, lookup, hI]
      · have := h6 (canonEnv bv env ++ junk) (allBv_append (allBv_canonEnv bv env) hjunk)
        simp [eval, canon, h1, h2, h4, h5, this]
    · simp [eval, canon, h1, h2, h3]
  | app f a ihf iha =>
    intro env junk hjunk
    obtain ⟨hf, ha⟩ := ht
    obtain ⟨f1, f2, f3⟩ := ihf hf env junk hjunk
    obtain ⟨a1, a2, a3⟩ := iha ha env junk hjunk
    have fs : (eval S I env ls f).2 = ls := congrArg Prod.snd f1
    have gs : (canon r bv (env.map Prod.fst) ms f).2 = ms := congrArg Prod.snd f2
    have as : (eval S I env ls a).2 = ls := congrArg Prod.snd a1
    have bs : (canon r bv (env.map Prod.fst) ms a).2 = ms := congrArg Prod.snd a2
    refine ⟨?_, ?_, ?_⟩
    · simp [eval, fs, as]
    · simp [canon, gs, bs]
    · simp [eval, canon, fs, gs, f3, a3]
  | bind x body ih =>
    intro env junk hjunk
    refine ⟨by simp [eval], by simp [canon], ?_⟩
    simp only [canon, eval, List.length_map]
    congr 2
    funext d
    have := (ih ht ((x, d) :: env) junk hjunk).2.2
    simp only [List.map_cons, canonEnv, List.cons_append] at this
    rw [this]
  | named t l _ => exact absurd ht (by simp [NoNamed])
  | attr t ih =>
    intro env junk hjunk
    simpa [eval, canon] using ih ht env junk hjunk

/-- Outside every binder, where labels are defined: the canonical form
has the value of the term, and the labels after it correspond again. -/
theorem eval_canon_top (hI : ∀ s, I' (r s) = I s) (hbv : ∀ a b, bv a = bv b → a = b) (hdisj : ∀ s k, r s ≠ bv k)
    (t : Tm) (ht : Top t) :
    ∀ (ls : List (String × D)) (ms : List (String × Tm)), LabRel S I' bv ls ms →
      LabRel S I' bv (eval S I [] ls t).2 (canon r bv [] ms t).2 ∧
      ∀ junk, AllBv bv junk → eval S I' junk [] (canon r bv [] ms t).1 = ((eval S I [] ls t).1, []) := by
  induction t with
  | atom s =>
    intro ls ms hl
    have h := eval_canon_under S I I' r bv hI hbv hdisj ls ms hl (.atom s) trivial []
    refine ⟨?_, fun junk hjunk => ?_⟩
    · have h0 := h [] (fun p hp => by cases hp)
      simp only [List.map_nil] at h0
      rw [h0.1, h0.2.1]; exact hl
    · simpa [canonEnv] using (h junk hjunk).2.2
  | app f a ihf iha =>
    intro ls ms hl
    obtain ⟨hf, ha⟩ := ht
    obtain ⟨f1, f2⟩ := ihf hf ls ms hl
    obtain ⟨a1, a2⟩ := iha ha _ _ f1
    refine ⟨by simpa [eval, canon] using a1, fun junk hjunk => ?_⟩
    simp only [canon, eval]
    rw [f2 junk hjunk]; simp only []; rw [a2 junk hjunk]
  | bind x body _ =>
    intro ls ms hl
    have h := eval_canon_under S I I' r bv hI hbv hdisj ls ms hl (.bind x body) ht []
    refine ⟨?_, fun junk hjunk => ?_⟩
    · have h0 := h [] (fun p hp => by cases hp)
      simp only [List.map_nil] at h0
      rw [h0.1, h0.2.1]; exact hl
    · simpa [canonEnv] using (h junk hjunk).2.2
  | named t l ih =>
    intro ls ms hl
    obtain ⟨h1, h2⟩ := ih ht ls ms hl
    refine ⟨?_, fun junk hjunk => by simpa [eval, canon] using h2 junk hjunk⟩
    simp only [eval, canon]
    exact ⟨rfl, h2, h1⟩
  | attr t ih =>
    intro ls ms hl
    simpa [eval, canon] using ih ht ls ms hl

end

/-- The values of the Assertions of a Printed_Goal, in their order. -/
def evalAll {D : Type} (S : Sem D) (I : String → D) : List (String × D) → List Tm → List D
  | _, [] => []
  | labels, t :: rest => (eval S I [] labels t).1 :: evalAll S I (eval S I [] labels t).2 rest

/-- The Assertions of the canonical printed form. -/
def canonAll (r : String → String) (bv : Nat → String) : List (String × Tm) → List Tm → List Tm
  | _, [] => []
  | labels, t :: rest => (canon r bv [] labels t).1 :: canonAll r bv (canon r bv [] labels t).2 rest

/-- A structure and an interpretation of the declared symbols under
which every Assertion is true. The declarations and definitions of a
Printed_Goal restrict the interpretations; a definition is an Assertion
here. -/
def Sat (P : List Tm) : Prop :=
  ∃ (D : Type) (S : Sem D) (I : String → D), ∀ v, v ∈ evalAll S I [] P → v = S.tt

theorem evalAll_canonAll {D : Type} (S : Sem D) (I I' : String → D) (r : String → String) (bv : Nat → String)
    (hI : ∀ s, I' (r s) = I s) (hbv : ∀ a b, bv a = bv b → a = b) (hdisj : ∀ s k, r s ≠ bv k)
    (P : List Tm) (hP : ∀ t, t ∈ P → Top t) :
    ∀ (ls : List (String × D)) (ms : List (String × Tm)), LabRel S I' bv ls ms →
      evalAll S I' [] (canonAll r bv ms P) = evalAll S I ls P := by
  induction P with
  | nil => intro _ _ _; rfl
  | cons t rest ih =>
    intro ls ms hl
    obtain ⟨h1, h2⟩ := eval_canon_top S I I' r bv hI hbv hdisj t (hP t (List.mem_cons_self ..)) ls ms hl
    have h3 := h2 [] (fun p hp => by cases hp)
    simp only [canonAll, evalAll]
    rw [h3]
    simp only []
    rw [ih (fun t ht => hP t (List.mem_cons_of_mem _ ht)) _ _ h1]

open Classical in
/-- P4.1.4: a Printed_Goal and its canonical printed form are
equisatisfiable. `r` is the renaming of the declared symbols, injective;
`bv` names the bound variables by their binders, and no name of it is a
name that `r` gives (the Canonical_Name grammar has no such name, and a
Printed_Goal with a token of such a form has a canonicalization
failure). No label of the Printed_Goal is defined under a binder. -/
theorem canon_equisat (r : String → String) (bv : Nat → String) (P : List Tm)
    (hr : ∀ a b, r a = r b → a = b) (hbv : ∀ a b, bv a = bv b → a = b) (hdisj : ∀ s k, r s ≠ bv k)
    (hP : ∀ t, t ∈ P → Top t) :
    Sat P ↔ Sat (canonAll r bv [] P) := by
  constructor
  · rintro ⟨D, S, I, h⟩
    -- The renamed symbol means what the symbol meant.
    let I' : String → D := fun n => if hn : ∃ s, r s = n then I (Classical.choose hn) else I n
    have hI : ∀ s, I' (r s) = I s := by
      intro s
      have hn : ∃ s', r s' = r s := ⟨s, rfl⟩
      have : Classical.choose hn = s := hr _ _ (Classical.choose_spec hn)
      simp only [I', dif_pos hn, this]
    refine ⟨D, S, I', ?_⟩
    rw [evalAll_canonAll S I I' r bv hI hbv hdisj P hP [] [] trivial]
    exact h
  · rintro ⟨D, S, I', h⟩
    refine ⟨D, S, fun s => I' (r s), ?_⟩
    rw [← evalAll_canonAll S (fun s => I' (r s)) I' r bv (fun _ => rfl) hbv hdisj P hP [] [] trivial]
    exact h

/-! ## Injectivity of the names -/

inductive Kind where
  | sort | function | hypothesis | goal | partition
  deriving DecidableEq, Repr, Inhabited

/-- A signature or a definition body, with its declared symbols resolved:
a declared symbol by its place among the declarations, any other token,
or a list (`nil` and `cons`). -/
inductive Tree where
  | sym (i : Nat)
  | tok (s : String)
  | nil
  | cons (a b : Tree)
  deriving DecidableEq, Inhabited

/-- A declared symbol: source name, kind, and its description (sort
signature and definition body). -/
structure Decl where
  name : String
  kind : Kind
  body : Tree
  deriving Inhabited

/-- The declarations of a Printed_Goal with the hashes it was printed with. -/
structure Goal where
  driver : String
  pipeline : String
  decls : List Decl

def Goal.at (P : Goal) (i : Nat) : Decl := P.decls.getD i ⟨"", .sort, .nil⟩

/-- What is hashed of a description: a declared symbol outside the
component by its Canonical_Name, one of the component by its place in
it. -/
inductive DTree where
  | name (n : String)
  | idx (k : Nat)
  | tok (s : String)
  | nil
  | cons (a b : DTree)
  deriving DecidableEq, Inhabited

/-- What a Canonical_Name is the hash of (design C8, steps 5 to 7). -/
inductive Pre where
  /-- A declared symbol: its component of the reference graph, and its
  place in it. -/
  | sym (driver pipeline : String) (members : List (Kind × String × DTree)) (index : Nat)
  | hyp (driver pipeline : String) (formula : DTree)
  | goal (driver pipeline path task : String) (formula : DTree)
  | part (driver pipeline : String) (formula : DTree)
  deriving DecidableEq

/-- An assignment of names: for each declared symbol its component, its
place in the component, and its name. -/
structure Asg where
  comp : Nat → List Nat
  pos : Nat → Nat
  given : Nat → String

def posIn : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: rest, j => if x = j then some 0 else (posIn rest j).map (· + 1)

theorem posIn_some {c : List Nat} {j k : Nat} (h : posIn c j = some k) : c[k]? = some j := by
  induction c generalizing k with
  | nil => cases h
  | cons x rest ih =>
    simp only [posIn] at h
    split at h
    · cases h; simp [*]
    · cases hr : posIn rest j with
      | none => simp [hr] at h
      | some k' =>
        simp [hr] at h
        subst h
        simpa using ih hr

def descr (a : Asg) (c : List Nat) : Tree → DTree
  | .sym j =>
    match posIn c j with
    | some k => .idx k
    | none => .name (a.given j)
  | .tok s => .tok s
  | .nil => .nil
  | .cons x y => .cons (descr a c x) (descr a c y)

def members (P : Goal) (a : Asg) (c : List Nat) : List (Kind × String × DTree) :=
  c.map fun j => ((P.at j).kind, (P.at j).name, descr a c (P.at j).body)

def InRange (n : Nat) : Tree → Prop
  | .sym j => j < n
  | .cons x y => InRange n x ∧ InRange n y
  | _ => True

/-- Every symbol of a description is a declared symbol. -/
def Scoped (P : Goal) : Prop := ∀ i, i < P.decls.length → InRange P.decls.length (P.at i).body

/-- The assignment is one of the Canonicalizer: every declared symbol is
in its component at its place, and its name is the hash of the component
and the place. Nothing is asked of the components here; that they are
those of the reference graph gives the converse (P4.1.5), which the
tests check. -/
def Valid (H : Pre → String) (P : Goal) (a : Asg) : Prop :=
  ∀ i, i < P.decls.length →
    (a.comp i)[a.pos i]? = some i ∧
    (∀ j, j ∈ a.comp i → j < P.decls.length) ∧
    a.given i = H (.sym P.driver P.pipeline (members P a (a.comp i)) (a.pos i))

/-- Two descriptions, symbol for symbol related by `S`. -/
def Match (S : Nat → Nat → Prop) : Tree → Tree → Prop
  | .sym i, .sym j => S i j
  | .tok s, .tok t => s = t
  | .nil, .nil => True
  | .cons a b, .cons c d => Match S a c ∧ Match S b d
  | _, _ => False

/-- Identical declarations (R4.1): the symbols are matched by source name
and kind, and so is every symbol that the first refers to, directly or
through others, with the same description up to the matching. `S` is the
matching on the symbols reached. -/
def Identical (P Q : Goal) (x y : Nat) : Prop :=
  ∃ S : Nat → Nat → Prop, S x y ∧ ∀ i j, S i j →
    i < P.decls.length ∧ j < Q.decls.length ∧ (P.at i).name = (Q.at j).name ∧ (P.at i).kind = (Q.at j).kind ∧
    Match S (P.at i).body (Q.at j).body

theorem match_flip {S : Nat → Nat → Prop} : ∀ (t u : Tree), Match S t u → Match (fun j i => S i j) u t
  | .sym _, .sym _, h => h
  | .tok _, .tok _, h => h.symm
  | .nil, .nil, _ => trivial
  | .cons a b, .cons c d, h => ⟨match_flip a c h.1, match_flip b d h.2⟩
  | .sym _, .tok _, h | .sym _, .nil, h | .sym _, .cons _ _, h => h.elim
  | .tok _, .sym _, h | .tok _, .nil, h | .tok _, .cons _ _, h => h.elim
  | .nil, .sym _, h | .nil, .tok _, h | .nil, .cons _ _, h => h.elim
  | .cons _ _, .sym _, h | .cons _ _, .tok _, h | .cons _ _, .nil, h => h.elim

/-- P4.1.15: the relation is the same from the other side. -/
theorem identical_symm {P Q : Goal} {x y : Nat} (h : Identical P Q x y) : Identical Q P y x := by
  obtain ⟨S, hxy, hS⟩ := h
  refine ⟨fun j i => S i j, hxy, fun j i hij => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS i j hij
  exact ⟨h2, h1, h3.symm, h4.symm, match_flip _ _ h5⟩

/-- Descriptions with one preimage are related symbol for symbol: a
symbol of the component with the symbol at the same place, a symbol
outside it with the symbol of the same name. -/
theorem descr_match {a b : Asg} {cx cy : List Nat} {n m : Nat} {T : Nat → Nat → Prop}
    (hidx : ∀ (k j j' : Nat), cx[k]? = some j → cy[k]? = some j' → T j j')
    (hname : ∀ j j', j < n → j' < m → a.given j = b.given j' → T j j') :
    ∀ (t u : Tree), InRange n t → InRange m u → descr a cx t = descr b cy u → Match T t u
  | .sym j, .sym j', hj, hj', h => by
    simp only [descr] at h
    cases h1 : posIn cx j with
    | none =>
      cases h2 : posIn cy j' with
      | none => simp [h1, h2] at h; exact hname j j' hj hj' h
      | some k => simp [h1, h2] at h
    | some k =>
      cases h2 : posIn cy j' with
      | none => simp [h1, h2] at h
      | some k' =>
        simp [h1, h2] at h
        subst h
        exact hidx k j j' (posIn_some h1) (posIn_some h2)
  | .tok s, .tok t, _, _, h => by simpa [descr] using h
  | .nil, .nil, _, _, _ => trivial
  | .cons x y, .cons z w, hx, hy, h => by
    simp only [descr, DTree.cons.injEq] at h
    exact ⟨descr_match hidx hname x z hx.1 hy.1 h.1, descr_match hidx hname y w hx.2 hy.2 h.2⟩
  | .sym j, .tok _, _, _, h | .sym j, .nil, _, _, h | .sym j, .cons _ _, _, _, h => by
    simp only [descr] at h
    cases h1 : posIn cx j <;> simp [h1] at h
  | .tok _, .sym j, _, _, h | .nil, .sym j, _, _, h | .cons _ _, .sym j, _, _, h => by
    simp only [descr] at h
    cases h1 : posIn cy j <;> simp [h1] at h
  | .tok _, .nil, _, _, h | .tok _, .cons _ _, _, _, h | .nil, .tok _, _, _, h | .nil, .cons _ _, _, _, h
  | .cons _ _, .tok _, _, _, h | .cons _ _, .nil, _, _, h => by simp [descr] at h

section
variable (H : Pre → String) (hH : ∀ p q, H p = H q → p = q)
variable (P Q : Goal) (a b : Asg) (hP : Valid H P a) (hQ : Valid H Q b) (sP : Scoped P) (sQ : Scoped Q)

/-- The matching that equal names give: two symbols at one place of two
components with the same members. -/
def Paired (x y : Nat) : Prop :=
  x < P.decls.length ∧ y < Q.decls.length ∧
  ∃ (cx cy : List Nat) (k : Nat), cx[k]? = some x ∧ cy[k]? = some y ∧ (∀ j, j ∈ cx → j < P.decls.length) ∧
    (∀ j, j ∈ cy → j < Q.decls.length) ∧ members P a cx = members Q b cy

include hH hP hQ in
theorem paired_of_name {x y : Nat} (hx : x < P.decls.length) (hy : y < Q.decls.length) (h : a.given x = b.given y) :
    P.driver = Q.driver ∧ P.pipeline = Q.pipeline ∧ Paired P Q a b x y := by
  obtain ⟨p1, p2, p3⟩ := hP x hx
  obtain ⟨q1, q2, q3⟩ := hQ y hy
  rw [p3, q3] at h
  have e := hH _ _ h
  simp only [Pre.sym.injEq] at e
  obtain ⟨e1, e2, e3, e4⟩ := e
  exact ⟨e1, e2, hx, hy, a.comp x, b.comp y, a.pos x, p1, e4 ▸ q1, p2, q2, e3⟩

include hH hP hQ sP sQ in
theorem paired_step {x y : Nat} (h : Paired P Q a b x y) :
    (P.at x).name = (Q.at y).name ∧ (P.at x).kind = (Q.at y).kind ∧
    Match (Paired P Q a b) (P.at x).body (Q.at y).body := by
  obtain ⟨hx, hy, cx, cy, k, kx, ky, rx, ry, hm⟩ := h
  have e : (members P a cx)[k]? = (members Q b cy)[k]? := by rw [hm]
  simp only [members, List.getElem?_map, kx, ky, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  refine ⟨e2, e1, ?_⟩
  refine descr_match (T := Paired P Q a b) ?_ ?_ _ _ (sP x hx) (sQ y hy) e3
  · intro k' j j' hj hj'
    exact ⟨rx j (List.mem_of_getElem? hj), ry j' (List.mem_of_getElem? hj'), cx, cy, k', hj, hj', rx, ry, hm⟩
  · intro j j' hj hj' hn
    exact (paired_of_name H hH P Q a b hP hQ hj hj' hn).2.2

include hH hP hQ sP sQ in
/-- P4.1.1 for declared symbols: two declared symbols with one
Canonical_Name have the same kind, were printed with the same Driver
hash and Transformation_Pipeline hash, and have identical declarations.
`H` is the hash function, taken to give one name to one preimage only. -/
theorem canon_injective {x y : Nat} (hx : x < P.decls.length) (hy : y < Q.decls.length)
    (h : a.given x = b.given y) :
    (P.at x).kind = (Q.at y).kind ∧ P.driver = Q.driver ∧ P.pipeline = Q.pipeline ∧ Identical P Q x y := by
  obtain ⟨d, p, pair⟩ := paired_of_name H hH P Q a b hP hQ hx hy h
  have step := fun i j (hij : Paired P Q a b i j) => paired_step H hH P Q a b hP hQ sP sQ hij
  exact ⟨(step x y pair).2.1, d, p, Paired P Q a b, pair, fun i j hij =>
    ⟨hij.1, hij.2.1, (step i j hij).1, (step i j hij).2.1, (step i j hij).2.2⟩⟩

/-- The kinds of Assertion, with what the name of a Negated_Goal_Assertion
has besides its formula: the goal path and the base Task_Hash. -/
inductive AKind where
  | hypothesis
  | goal (path task : String)
  | partition
  deriving DecidableEq

def AKind.kind : AKind → Kind
  | .hypothesis => .hypothesis
  | .goal _ _ => .goal
  | .partition => .partition

/-- The canonical formula of an Assertion: every declared symbol by its
Canonical_Name. -/
def formula (a : Asg) (t : Tree) : DTree := descr a [] t

def assertionName (k : AKind) (t : Tree) : String :=
  match k with
  | .hypothesis => H (.hyp P.driver P.pipeline (formula a t))
  | .goal path task => H (.goal P.driver P.pipeline path task (formula a t))
  | .partition => H (.part P.driver P.pipeline (formula a t))

include hH hP hQ sP sQ in
/-- P4.1.1 for Assertions: two Assertions with one Canonical_Name have
the same kind (and, as Negated_Goal_Assertions, the same goal path and
Task_Hash: P4.1.9), were printed with the same hashes, and have
identical canonical formulas; and the declared symbols at the same
places of the two have identical declarations. -/
theorem canon_injective_assertions {k l : AKind} {t u : Tree} (ht : InRange P.decls.length t)
    (hu : InRange Q.decls.length u) (h : assertionName H P a k t = assertionName H Q b l u) :
    k = l ∧ P.driver = Q.driver ∧ P.pipeline = Q.pipeline ∧ formula a t = formula b u ∧
    Match (Identical P Q) t u := by
  have sym : ∀ j j', j < P.decls.length → j' < Q.decls.length → a.given j = b.given j' → Identical P Q j j' :=
    fun j j' hj hj' hn => (canon_injective H hH P Q a b hP hQ sP sQ hj hj' hn).2.2.2
  have idx : ∀ (k : Nat) j j', ([] : List Nat)[k]? = some j → ([] : List Nat)[k]? = some j' → Identical P Q j j' := by
    intro k j j' hj; simp at hj
  cases k <;> cases l <;> simp only [assertionName] at h <;> have e := hH _ _ h <;>
    simp only [Pre.hyp.injEq, Pre.goal.injEq, Pre.part.injEq, reduceCtorEq] at e
  · exact ⟨rfl, e.1, e.2.1, e.2.2, descr_match idx sym t u ht hu e.2.2⟩
  · obtain ⟨e1, e2, e3, e4, e5⟩ := e
    subst e3 e4
    exact ⟨rfl, e1, e2, e5, descr_match idx sym t u ht hu e5⟩
  · exact ⟨rfl, e.1, e.2.1, e.2.2, descr_match idx sym t u ht hu e.2.2⟩

include hH hP in
/-- No declared symbol has the name of an Assertion. -/
theorem canon_kinds_apart {x : Nat} (hx : x < P.decls.length) (k : AKind) (t : Tree) :
    a.given x ≠ assertionName H Q b k t := by
  intro h
  rw [(hP x hx).2.2] at h
  cases k <;> simp only [assertionName] at h <;> exact absurd (hH _ _ h) (by simp)

end

/-! ### The names that the reference gives -/

def inRangeB (n : Nat) : Tree → Bool
  | .sym j => decide (j < n)
  | .cons x y => inRangeB n x && inRangeB n y
  | _ => true

theorem inRange_of_inRangeB {n : Nat} : ∀ {t : Tree}, inRangeB n t = true → InRange n t
  | .sym _, h => by simpa [inRangeB] using h
  | .tok _, _ => trivial
  | .nil, _ => trivial
  | .cons x y, h => by
    simp only [inRangeB, Bool.and_eq_true] at h
    exact ⟨inRange_of_inRangeB h.1, inRange_of_inRangeB h.2⟩

/-- Whether an assignment is one of the Canonicalizer: `Valid` and
`Scoped`, computed. -/
def validB (H : Pre → String) (P : Goal) (a : Asg) : Bool :=
  (List.range P.decls.length).all fun i =>
    (a.comp i)[a.pos i]? == some i &&
    (a.comp i).all (fun j => decide (j < P.decls.length)) &&
    a.given i == H (.sym P.driver P.pipeline (members P a (a.comp i)) (a.pos i)) &&
    inRangeB P.decls.length (P.at i).body

theorem valid_of_validB {H : Pre → String} {P : Goal} {a : Asg} (h : validB H P a = true) :
    Valid H P a ∧ Scoped P := by
  simp only [validB, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨fun i hi => ⟨(h i hi).1.1.1, (h i hi).1.1.2, (h i hi).1.2⟩, fun i hi => inRange_of_inRangeB (h i hi).2⟩

/-- The names of the declared symbols of a Printed_Goal: `find` gives the
components of the reference graph and the places in them (the reference
`canon` of `DP/Ref/Canon.lean` computes them), and the names are kept
only if they are those of the components. -/
def assign (H : Pre → String) (P : Goal) (find : Goal → Asg) : Option Asg :=
  if validB H P (find P) then some (find P) else none

/-- P4.1.1 for the names that the reference gives. -/
theorem assign_injective (H : Pre → String) (hH : ∀ p q, H p = H q → p = q) (P Q : Goal) (f g : Goal → Asg)
    (a b : Asg) (hP : assign H P f = some a) (hQ : assign H Q g = some b) {x y : Nat}
    (hx : x < P.decls.length) (hy : y < Q.decls.length) (h : a.given x = b.given y) :
    (P.at x).kind = (Q.at y).kind ∧ P.driver = Q.driver ∧ P.pipeline = Q.pipeline ∧ Identical P Q x y := by
  simp only [assign] at hP hQ
  split at hP <;> simp at hP
  split at hQ <;> simp at hQ
  subst hP hQ
  rename_i vP vQ
  exact canon_injective H hH P Q _ _ (valid_of_validB vP).1 (valid_of_validB vQ).1 (valid_of_validB vP).2
    (valid_of_validB vQ).2 hx hy h

end DP.Canon

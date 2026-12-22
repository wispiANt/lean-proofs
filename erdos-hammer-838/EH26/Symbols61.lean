module

public import EH26.Describe60Reads
public import EH26.Direct59
public import EH26.Symbols60

/-! Evaluate the same list of formal symbols throughout one
game. A pivot changes which occurrences name those symbols. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Symbols61
open Std Lean.Grind Sweep Sweep.Flags Erdos838.Group Erdos838.Sweep
open Describe60
variable {A r : Nat} {D J L I K : Type}

/-- A fixed ordered set of keys, with a name for each key on each side
of a pivot. Unused names may be dropped when reading a column. -/
structure Keys (J L : Type) where
  list : List J
  nodup : list.Nodup
  name : Nat → Bool → J → Bool × L × Nat
  keep : Nat → Bool → Bool × L × Nat → Bool

def Keys.project (t : Keys J L) (p : Nat) (s : Bool) (x : Pivot.Column L I) :
    Flags.Col J I := fun j => x (t.name p s j)

variable (m : Pivot57.Menu A r D L I) [DecidableEq D] (t : Keys J L)
    (d : Directions I) (o : Pivot.OrderTable L)

/-- The order and support checks for one game length. -/
structure Fits (n : Nat) : Prop where
  order : ∀ p, p < n → ∀ s,
    (Pivot.names d o m.labels n s).filter (t.keep p s) = t.list.map (t.name p s)
  support : ∀ u : Word A, u.n = n → ∀ s,
    Supported (t.keep u.p s) (Pivot.names d o m.labels n s)
      (Pivot.generators m.table m.cat u r)

/-- Local coefficient data independent of pivot choice. -/
structure Blocks (A : Nat) (J I : Type) where
  observe : List Nat → List (Fin A) → List (Flags.Col J I)
  column : Nat → Fin A → List (Flags.Col J I)
  common : List (Flags.Col J I)
  optionCol : Nat → Fin A → Fin A → List (Flags.Col J I)
  optionQ : Nat → Fin A → Fin A → List (Flags.Col J I)

def colors (u : Word A) (s : Bool) := if s then pivot u.color u.p u.alt else u.color

variable (b : Blocks A J I)

/-- Check each occurrence before evaluating coefficients. In particular,
the earlier column only depends on its own rank and color. -/
structure Matches (n : Nat) : Prop where
  tests : ∀ u : Word A, u.n = n → ∀ s, ∀ xs ∈ Cert50.parts (List.range n),
    (m.observations u xs).map (t.project u.p s) = b.observe xs (xs.map (colors u s))
  here : ∀ u : Word A, u.n = n → ∀ s : Bool,
    (m.block u [] (m.col (u.color u.p) u.alt)).map (t.project u.p s) =
      if s then b.column u.p u.alt else b.optionCol u.p (u.color u.p) u.alt
  past : ∀ u : Word A, u.n = n → ∀ s, ∀ i, i < u.p →
    (m.past u i).map (t.project u.p s) = b.column i (u.color i)
  last : ∀ u : Word A, u.n = n → ∀ s : Bool,
    (m.block u [] (m.common (u.color u.p) u.alt)).map (t.project u.p s) =
      if s then b.common else b.optionQ u.p (u.color u.p) u.alt

variable [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
    [OrderedRing K] [DecidableEq K] [DecidableLT K] (β : Basis I K)

/-- Evaluation uses no side, pivot or choice of alternative color. -/
def value (x : Flags.Col J I) : Formal Nat K :=
  (symbols β (rank t.list) t.list (descending _ t.nodup)).value x

variable {n : Nat}

theorem project_lead (p : Nat) (s : Bool) (x : Pivot.Column L I) :
    d.leading x (t.list.map (t.name p s)) = d.leading (t.project p s x) t.list := by
  generalize t.list = xs
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,Directions.leading,ih,Keys.project]

def side (fit : Fits m t β.directions o n) (u : Word A) (hn : u.n = n) (s : Bool) :
    m.Read u β.directions o (Formal Nat K) s := by
  subst n
  apply Describe60.extend (fit.support u rfl s)
  let a := (symbols β (rank t.list) t.list (descending _ t.nodup))
  refine ⟨fun x => value t β (t.project u.p s x),?_,?_,?_⟩
  · exact fun x y _ _ => a.sum_eq (t.project u.p s x) (t.project u.p s y)
  · intro x _
    rw [fit.order u.p u.hp s,project_lead,a.lead]
    change polarity (value t β _) = some false ↔ _
    unfold polarity; split <;> grind
  · intro x _
    rw [fit.order u.p u.hp s,project_lead,a.lead]
    change polarity (value t β _) = some true ↔ _
    unfold polarity; split <;> grind

theorem side_value (fit : Fits m t β.directions o n) (u : Word A) (hn : u.n = n) (s : Bool) :
    (side m t o β fit u hn s).value = value t β ∘ t.project u.p s := by
  subst n
  rfl

def lower (n : Nat) (w : Nat → Fin A) :=
  ((m.tuples n).flatMap fun xs => b.observe xs (xs.map w)).map (value t β)

theorem tests (fit : Fits m t β.directions o n) (ok : Matches m t b n)
    (u : Word A) (hn : u.n = n) (s : Bool) :
    ((m.tuples u.n).flatMap (m.observations u)).map (side m t o β fit u hn s).value =
    lower m t b β n (colors u s) := by
  subst n
  rw [side_value,← List.map_map,lower,List.map_flatMap]
  congr 1
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  exact fun xs h => ok.tests u rfl s xs ((m.mem_tuples _ _).mp h)

variable {Z B C Y G : Type}
    (g : Game Z B C Y G (Formal Nat K) (Linear.Row → Prop)) (code : C → Fin A)

/-- Retain the field data and rules, installing the formal group entries. -/
def game : Game Z B C Y G (Formal Nat K) (Linear.Row → Prop) :=
  { g with
    model := Linear.cone
    lower := fun w => lower m t b β g.n (code ∘ w)
    col := fun w i => (b.column i (code (w i))).map (value t β)
    common := fun _ => b.common.map (value t β)
    optionCol := fun w i c => (b.optionCol i (code (w i)) (code c)).map (value t β)
    optionQ := fun w i c => (b.optionQ i (code (w i)) (code c)).map (value t β) }

end EH26.Frame.Symbols61

module

public import EH26.Menu62

/-! Slot identities for compatible pivots. Only changes that are legal
at the same position in the same game require a comparison. -/

@[expose] public section
namespace EH26.Frame.Pivot67
open Std Lean.Grind Sweep Sweep.Flags Erdos838.Group Erdos838.Sweep
open Describe60 Symbols61
variable {A r : Nat} {D J L I K : Type}
    (legal : Fin A → Fin A → Bool) (m : Pivot57.Menu A r D L I)

/-- Do not supply a generator for any incompatible pair, even for
an empty tuple or an earlier role. -/
def mask : Pivot57.Menu A r D L I :=
  { m with
    obs := fun a b ps => if legal a b then m.obs a b ps else []
    col := fun a b => if legal a b then m.col a b else []
    earlier := fun a b c => if legal a b then m.earlier a b c else []
    common := fun a b => if legal a b then m.common a b else [] }

theorem emit (a b : Fin A) (ps : List (Fin A × Ordering)) :
    (mask legal m).emit a b ps = if legal a b then m.emit a b ps else [] := by
  cases h : legal a b
  · simp only [mask,Pivot57.Menu.emit,h,Bool.false_eq_true,if_false,List.nil_append]
    split <;> rfl
  simp [mask,Pivot57.Menu.emit,h]

theorem empty (u : Word A) (bad : legal (u.color u.p) u.alt = false) :
    (mask legal m).entries u = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨xs,_,h⟩ := ((mask legal m).entries_iff u x).mp hx
  simp [emit,bad,Pivot57.Menu.block] at h

noncomputable section
variable [DecidableEq D] (t : Keys J L) (o : Pivot.OrderTable L)
    (b : Blocks A J I)
structure Matches (n : Nat) : Prop where
  tests : ∀ u : Word A, u.n = n → legal (u.color u.p) u.alt = true → ∀ s, ∀ xs ∈ Cert50.parts (List.range n),
    (m.observations u xs).map (t.project u.p s) = b.observe xs (xs.map (colors u s))
  here : ∀ u : Word A, u.n = n → legal (u.color u.p) u.alt = true → ∀ s : Bool,
    (m.block u [] (m.col (u.color u.p) u.alt)).map (t.project u.p s) =
      if s then b.column u.p u.alt else b.optionCol u.p (u.color u.p) u.alt
  past : ∀ u : Word A, u.n = n → legal (u.color u.p) u.alt = true → ∀ s, ∀ i, i < u.p →
    (m.past u i).map (t.project u.p s) = b.column i (u.color i)
  last : ∀ u : Word A, u.n = n → legal (u.color u.p) u.alt = true → ∀ s : Bool,
    (m.block u [] (m.common (u.color u.p) u.alt)).map (t.project u.p s) =
      if s then b.common else b.optionQ u.p (u.color u.p) u.alt

variable [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
    [OrderedRing K] [DecidableEq K] [DecidableLT K] (β : Basis I K)

variable {n : Nat}
theorem tests (fit : Fits m t β.directions o n) (ok : Matches legal m t b n)
    (u : Word A) (hn : u.n = n) (hu : legal (u.color u.p) u.alt = true) (s : Bool) :
    ((m.tuples u.n).flatMap (m.observations u)).map (side m t o β fit u hn s).value =
    lower m t b β n (colors u s) := by
  subst n
  rw [side_value,← List.map_map,lower,List.map_flatMap]
  congr 1
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  exact fun xs h => ok.tests u rfl hu s xs ((m.mem_tuples _ _).mp h)

variable {Z B C Y G : Type}
    (g : Game Z B C Y G (Formal Nat K) (Linear.Row → Prop)) (code : C → Fin A)


variable (compat : ∀ i x y, g.allowed i x → g.allowed i y → legal (code x) (code y) = true)
include compat
theorem represents (fit : Fits m t β.directions o g.n) (ok : Matches legal m t b g.n) :
    Pivot57.Represents m β.directions o (game m t b β g code) code := by
  intro w hw i hi c ha
  let u := Pivot57.word (game m t b β g code) code w i hi c
  have hn : u.n = g.n := rfl
  have hu : legal (u.color u.p) u.alt = true := compat i _ _ (hw i hi) ha
  have hc : colors u true = code ∘ pivot w i c := by
    funext j
    by_cases h : j = i <;> simp [colors,u,Pivot57.word,pivot,h]
  refine ⟨side m t o β fit u hn false,side m t o β fit u hn true,?_,?_⟩
  · constructor
    · exact tests legal m t o b β fit ok u hn hu false
    · rw [side_value,← List.map_map,ok.here u hn hu]; rfl
    · intro j hj
      rw [side_value,← List.map_map,ok.past u hn hu false j hj]; rfl
    · rw [side_value,← List.map_map,ok.last u hn hu]; rfl
  · constructor
    · exact (tests legal m t o b β fit ok u hn hu true).trans (congrArg (lower m t b β g.n) hc)
    · rw [side_value,← List.map_map,ok.here u hn hu]
      simp [game,pivot,u,Pivot57.word]
    · intro j hj
      have ne : j ≠ i := Nat.ne_of_lt hj
      rw [side_value,← List.map_map,ok.past u hn hu true j hj]
      simp [game,pivot,u,Pivot57.word,ne]
    · rw [side_value,← List.map_map,ok.last u hn hu]; rfl

theorem formalPairs [DecidableEq L] (fit : Fits m t β.directions o g.n) (ok : Matches legal m t b g.n)
    (passed : Pivot.test m.table m.cat β.directions o r = true) :
    Direct59.Pairs (game m t b β g code) :=
  Direct59.of_menu _ m _ o code passed (represents legal m t o b β g code compat fit ok)

end
end EH26.Frame.Pivot67

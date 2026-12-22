module

/-! A down-closed set of cells in [1,A] × [1,B] as a lattice path. y t is the
largest first coordinate reached on the antidiagonal t. A square inside one ideal
and outside another becomes a gap of its side at one time. -/

@[expose] public section
namespace Connect
open Classical

noncomputable def height (G : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => if G (n+1) then n+1 else height G n

theorem height_le (G : Nat → Prop) (n : Nat) : height G n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [height]; split <;> omega

theorem le_height {G : Nat → Prop} {n i : Nat} (h : G i) (hi : i ≤ n) : i ≤ height G n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [height]
    split
    · exact hi
    · next no =>
      have : i ≠ n+1 := fun e => no (e ▸ h)
      exact ih (by omega)

theorem height_mem (G : Nat → Prop) (n : Nat) : height G n = 0 ∨ G (height G n) := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    rw [height]
    split
    · exact .inr ‹_›
    · exact ih

/-- The set of the antidiagonal t. Cells with second coordinate ≤ 0 count as present. -/
def On (I : Nat → Nat → Prop) (B t i : Nat) : Prop := i + B ≤ t ∨ I i (i + B - t)

noncomputable def path (I : Nat → Nat → Prop) (A B t : Nat) : Nat := height (On I B t) A

structure Shape (I : Nat → Nat → Prop) (A B : Nat) : Prop where
  down : ∀ p q p' q', I p q → p' ≤ p → q' ≤ q → I p' q'
  bound : ∀ p q, I p q → p ≤ A ∧ q ≤ B

variable {I : Nat → Nat → Prop} {A B : Nat} (h : Shape I A B)
include h

theorem Shape.start : path I A B 0 = 0 := by
  rcases height_mem (On I B 0) A with e|e
  · exact e
  · apply Classical.byContradiction
    intro no
    change ¬ height (On I B 0) A = 0 at no
    rcases e with e|e
    · omega
    · have := (h.bound _ _ e).2; omega

omit h in
theorem path_stop : path I A B (A+B) = A :=
  Nat.le_antisymm (height_le _ _) (le_height (.inl (Nat.le_refl _)) (Nat.le_refl _))

theorem Shape.step (t : Nat) :
    path I A B t ≤ path I A B (t+1) ∧ path I A B (t+1) ≤ path I A B t + 1 := by
  constructor
  · rcases height_mem (On I B t) A with e|e
    · unfold path; omega
    · apply le_height _ (height_le _ _)
      rcases e with e|e
      · exact .inl (by omega)
      · exact .inr (h.down _ _ _ _ e (Nat.le_refl _) (by omega))
  · rcases height_mem (On I B (t+1)) A with e|e
    · unfold path; omega
    · have b := height_le (On I B (t+1)) A
      by_cases z : height (On I B (t+1)) A = 0
      · unfold path; omega
      have := le_height (G:=On I B t) (n:=A) (i:=height (On I B (t+1)) A - 1) (by
        rcases e with e|e
        · exact .inl (by omega)
        · exact .inr (h.down _ _ _ _ e (by omega) (by omega))) (by omega)
      unfold path; omega

theorem Shape.low {X Z : Nat} (hz : Z ≤ B) (no : ¬I (X+1) (Z+1)) : path I A B (B+X-Z) ≤ X := by
  rcases height_mem (On I B (B+X-Z)) A with e|e
  · unfold path; omega
  · apply Nat.le_of_not_lt
    intro lt
    unfold path at lt
    rcases e with e|e
    · omega
    · exact no (h.down _ _ _ _ e (by omega) (by omega))

theorem Shape.high {X Z j : Nat} (hz : Z ≤ B) (i : I (X+j) (Z+j)) :
    X + j ≤ path I A B (B+X-Z) := by
  apply le_height _ (h.bound _ _ i).1
  exact .inr (by rw [show X+j+B-(B+X-Z) = Z+j by omega]; exact i)

end Connect

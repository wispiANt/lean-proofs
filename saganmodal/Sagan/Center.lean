module
public import Sagan.Counts
public section
namespace Sagan
open Finset

private def Centered (f : ℤ → ℚ) (s : ℤ) : Prop :=
  ∀ i j : ℤ, i ≤ j →
    (i+j ≤ s → f i ≤ f j) ∧ (s ≤ i+j → f j ≤ f i)

private theorem slide {f : ℤ → ℚ} {s : ℤ} (hf : Centered f s) (h : ℕ) :
    Centered (win h f) (s+h+1) := by
  induction h with
  | zero => intro i j _; simp [win]
  | succ h ih =>
    intro i j hij
    rcases hij.eq_or_lt with rfl | lt
    · simp
    -- Pair the first term of the earlier window with the last of the later one.
    have left : win (h+1) f i = win h f i + f (i-h-1) := sum_range_succ _ _
    have right : win (h+1) f j = win h f (j-1) + f (j-1) := by
      unfold win
      rw [sum_range_succ']
      congr 1
      · exact sum_congr rfl fun k _ => congrArg f (by omega)
      · simp
    rw [left, right]
    have inner := ih i (j-1) (by omega)
    have outer := hf (i-h-1) (j-1) (by omega)
    constructor
    · intro hle
      exact add_le_add (inner.1 (by omega)) (outer.1 (by omega))
    · intro hge
      exact add_le_add (inner.2 (by omega)) (outer.2 (by omega))

private theorem countsCentered (c : List ℕ) :
    Centered (a c) ((c.sum : ℤ) + c.length) := by
  induction c with
  | nil =>
    intro i j hij
    simp only [a, P, point, one, List.sum_nil, List.length_nil, Nat.cast_zero]
    split <;> split <;> simp <;> omega
  | cons h c ih =>
    rw [show a (h::c) = win h (a c) by funext n; rfl]
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_succ]
    convert slide ih h using 1
    omega

theorem center (c : List ℕ) (n : ℤ) :
    (2*n+1 ≤ (c.sum : ℤ) + c.length → a c n ≤ a c (n+1)) ∧
    ((c.sum : ℤ) + c.length ≤ 2*n+1 → a c (n+1) ≤ a c n) := by
  rw [show 2*n+1 = n+(n+1) by omega]
  exact countsCentered c n (n+1) (by omega)

end Sagan

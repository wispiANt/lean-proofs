module

public import Mathlib.Algebra.Order.Floor.Ring
public import Joined.Location.CellPartition

@[expose] public section

namespace Window.Location

open Finset

/-- The integer rounding in §19.4 leaves enough labels for the
homogeneous support condition and keeps all cell sizes comparable to r. -/
theorem end_test_rounding (r d t : ℕ) (ε : ℝ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1/1000) (hd : 0 < d)
    (hr : 4 ≤ ε*(r:ℝ)) (ht : 3*ε*(r:ℝ) ≤ t) :
    let L := r*d
    let q := ⌊ε*(r:ℝ)/2⌋₊
    let h := ⌊(t:ℝ)-3*ε*(r:ℝ)⌋₊
    0 < q ∧ q ≤ L ∧ h+2*q ≤ t ∧
      ε*(r:ℝ) ≤ ((t-h-2*q:ℕ):ℝ) ∧
      (∀ x : Fin L,
        ε*(r:ℝ)/4 ≤ ((univ.filter fun y : Fin L => cellIndex q y = cellIndex q x).card:ℝ) ∧
        ((univ.filter fun y : Fin L => cellIndex q y = cellIndex q x).card:ℝ) ≤ ε*(r:ℝ)) := by
  intro L q h
  have h₁ : ε*(r:ℝ)/2 < (q:ℝ)+1 := Nat.lt_floor_add_one _
  have h₂ : (q:ℝ) ≤ ε*(r:ℝ)/2 := Nat.floor_le (by positivity)
  have hh : (h:ℝ) ≤ (t:ℝ)-3*ε*(r:ℝ) := Nat.floor_le (sub_nonneg.mpr ht)
  have hq' : ε*(r:ℝ)/4 ≤ (q:ℝ) := by linarith only [h₁,hr]
  have hq : 0 < q := by exact_mod_cast (show (0:ℝ) < q by linarith)
  have hqL : q ≤ L := by
    have hqr : (q:ℝ) ≤ r := by
      nlinarith only [h₂,mul_le_mul_of_nonneg_right hε₁ (Nat.cast_nonneg (α:=ℝ) r)]
    have hqr' : q ≤ r := by exact_mod_cast hqr
    exact hqr'.trans (Nat.le_mul_of_pos_right r hd)
  have hT : h+2*q ≤ t := by
    have hr' : (h:ℝ)+2*(q:ℝ) ≤ t := by linarith
    exact_mod_cast hr'
  refine ⟨hq,hqL,hT,?_,?_⟩
  · rw [Nat.cast_sub (show 2*q ≤ t-h by omega),Nat.cast_sub (by omega : h ≤ t)]
    push_cast
    linarith only [h₂,hh,hr]
  · intro x
    have hc := cell_index_fiber_bounds hq hqL x
    exact ⟨hq'.trans (by exact_mod_cast hc.1),
      (show ((univ.filter fun y : Fin L => cellIndex q y = cellIndex q x).card:ℝ) < 2*(q:ℝ) by
        exact_mod_cast hc.2).le.trans (by linarith)⟩

end Window.Location
